-- Prove2me | Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
-- name    : CVQC_QuantumCircuits_6d59aec5c0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T17:29:26.28697+00:00
-- url     : https://prove2.me/theorems/6217c9cf-9202-562d-b0f3-9a709651f44d
-- title:
--   Native gate conjugation, teleportation, and finite report semantics
-- statement:
--   - **Complex Conjugation.** Each generator is symmetric, so the native inverse of a single gate is also its computational-basis complex conjugate.
--   - **Teleportation.** The encrypted CZ pulls the two updated pads to the left of the plaintext CZ.
--   - **Phase Transport.** An eighth-root Fourier character on the private equatorial label.
--   - **Finite State Readout.** A fixed finite-state scan with a finite terminal readout is a polynomial-time string function.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeComplexConjugation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeComplexConjugation.lean), [Lem_QSampVerif_Teleportation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_Teleportation.lean), [Lem_QSampVerif_PhaseTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PhaseTransport.lean), [Lem_QSampVerif_FiniteStateReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FiniteStateReadout.lean), [Lem_QSampVerif_NativeControlledSwap](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeControlledSwap.lean), [Lem_QSampVerif_FixedSecretControlledSwap](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FixedSecretControlledSwap.lean), [Lem_QSampVerif_NativeDistillationAccept](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationAccept.lean), [Lem_QSampVerif_NativeTicketInterval](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeTicketInterval.lean), [Lem_QSampVerif_PreparationComposition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PreparationComposition.lean), [Lem_QSampVerif_TagComposition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TagComposition.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeComplexConjugation.lean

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

import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
import Definitions.hex_95.hex_24.Def_QSampVerif_PauliBinary
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_80.hex_ea.Def_QSampVerif_cssGroup
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Theorems.hex_a3.hex_13.Thm_QSampVerif_runLayered_preserves_born_weight
import Definitions.hex_5f.hex_f7.Def_CVQC_ExistingTheory_d25d2fb5c8
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeComplexConjugation


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable section

private theorem cvqcPrivate1_apply1_conj {n : ℕ} (U : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 (U.map star) i (fun y => star (ψ y)) = fun x => star (apply1 U i ψ x) := by
  funext x
  simp [apply1, star_mul]
  ring

private theorem cvqcPrivate1_tMat_conj : tMat ^ 7 = tMat.map star := by
  have hDiag : tMat = Matrix.diagonal fun b : Bool => if b then eighthRoot else 1 := by
    ext a b
    cases a <;> cases b <;> simp [tMat, eighthRoot]
  have hRoot : eighthRoot ^ 7 = star eighthRoot := by
    have hCycle : eighthRoot ^ 8 = 1 := by
      rw [show 8 = 4 * 2 by decide, pow_mul, eighthRoot_four]
      norm_num
    have hNorm : eighthRoot * star eighthRoot = 1 := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, eighthRoot_norm]
      norm_num
    calc
      _ = eighthRoot ^ 7 * (eighthRoot * star eighthRoot) := by rw [hNorm, mul_one]
      _ = (eighthRoot ^ 7 * eighthRoot) * star eighthRoot := by rw [mul_assoc]
      _ = _ := by rw [← pow_succ, hCycle, one_mul]
  rw [hDiag, Matrix.diagonal_pow]
  ext a b
  cases a <;> cases b <;> simp [hRoot]

private theorem cvqcPrivate1_sMat_conj : sMat ^ 3 = sMat.map star := by
  have hDiag : sMat = Matrix.diagonal fun b : Bool => if b then Complex.I else 1 := by
    ext a b
    cases a <;> cases b <;> simp [sMat]
  have hI : Complex.I ^ 3 = star Complex.I := by
    rw [show 3 = 2 + 1 by decide, pow_succ, Complex.I_sq]
    simp
  rw [hDiag, Matrix.diagonal_pow]
  ext a b
  cases a <;> cases b <;> simp [hI]

private theorem cvqcPrivate1_hMat_conj : hMat.map star = hMat := by
  ext a b
  cases a <;> cases b <;> simp [hMat, Complex.conj_ofReal, ← Complex.ofReal_inv]

private theorem cvqcPrivate1_xMat_conj : xMat.map star = xMat := by
  ext a b
  cases a <;> cases b <;> simp [xMat]

/-- Each generator is symmetric, so the native inverse of a single gate is
also its computational-basis complex conjugate. -/
theorem inverseInstruction_conj {n : ℕ} (g : Instr n) (ψ : QState n) :
    runLayer (inverseInstruction g) (fun y => star (ψ y)) = fun x => star (g.apply ψ x) := by
  cases g with
  | h i =>
    change apply1 hMat i (fun y => star (ψ y)) = _
    exact cvqcPrivate1_hMat_conj ▸ cvqcPrivate1_apply1_conj hMat i ψ
  | s i =>
    change runLayer (List.replicate 3 (.s i)) (fun y => star (ψ y)) = _
    rw [repeatedOneWire (.s i) sMat i rfl, cvqcPrivate1_sMat_conj]
    exact cvqcPrivate1_apply1_conj sMat i ψ
  | t i =>
    change runLayer (List.replicate 7 (.t i)) (fun y => star (ψ y)) = _
    rw [repeatedOneWire (.t i) tMat i rfl, cvqcPrivate1_tMat_conj]
    exact cvqcPrivate1_apply1_conj tMat i ψ
  | x i =>
    change apply1 xMat i (fun y => star (ψ y)) = _
    exact cvqcPrivate1_xMat_conj ▸ cvqcPrivate1_apply1_conj xMat i ψ
  | cnot i j _ => rfl

/-- Keep the original instruction order while conjugating every entry.
Applying this to the honest Bob rotations gives Alice's transposed effects. -/
def conjugateNativeCircuit {n : ℕ} (c : Layered n) : Layered n :=
  singletonLayers [c.flatten.flatMap inverseInstruction]

theorem conjugateNativeCircuit_run {n : ℕ} (c : Layered n) (ψ : QState n) :
    runLayered (conjugateNativeCircuit c) (fun y => star (ψ y)) =
      fun x => star (runLayered c ψ x) := by
  rw [conjugateNativeCircuit, singletonLayers_run, runLayered_eq_runLayer_flatten c]
  change runLayer (c.flatten.flatMap inverseInstruction) (fun y => star (ψ y)) =
    fun x => star (runLayer c.flatten ψ x)
  induction c.flatten generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    have hApp : runLayer ((g :: gs).flatMap inverseInstruction) (fun y => star (ψ y)) =
        runLayer (gs.flatMap inverseInstruction) (runLayer (inverseInstruction g) (fun y => star (ψ y))) :=
      List.foldl_append ..
    rw [hApp, inverseInstruction_conj, ih]
    rfl

theorem conjugateNativeCircuit_valid {n : ℕ} (c : Layered n) :
    ∀ l ∈ conjugateNativeCircuit c, LayerOk l := singletonLayers_layerOk _

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_Teleportation


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

private theorem cvqcPrivate2_controlledZ_sq :
    controlled pauliZ * controlled pauliZ = (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [controlled, pauliZ, Matrix.mul_apply, Fintype.sum_prod_type]

/-- The encrypted CZ pulls the two updated pads to the left of the plaintext CZ. -/
theorem encryptedCZ_pad_order (x y : ZMod 2) (t u : ZMod 8) :
    let k := updateCZ x t y u
    ∃ phase : ℂ, ‖phase‖ = 1 ∧
      controlled pauliZ * (padXT x t ⊗ₖ padXT y u) =
        phase • ((padXT k.1 k.2.1 ⊗ₖ padXT k.2.2.1 k.2.2.2) * controlled pauliZ) := by
  obtain ⟨phase, hNorm, h⟩ := VerifiedMilestones.lemma_4_3 x y t u
  refine ⟨phase, hNorm, ?_⟩
  have he := congrArg (fun M => controlled pauliZ * M * controlled pauliZ) h
  simp only [Matrix.mul_assoc, cvqcPrivate2_controlledZ_sq, Matrix.mul_one, Matrix.mul_smul] at he
  simpa only [← Matrix.mul_assoc (controlled pauliZ) (controlled pauliZ), cvqcPrivate2_controlledZ_sq,
    Matrix.one_mul, Matrix.smul_mul] using he

private abbrev cvqcPrivate2_TwoPadKeys := ZMod 2 × ZMod 8 × ZMod 2 × ZMod 8

private def cvqcPrivate2_updatedCZKeys (k : cvqcPrivate2_TwoPadKeys) : cvqcPrivate2_TwoPadKeys := updateCZ k.1 k.2.1 k.2.2.1 k.2.2.2

private theorem cvqcPrivate2_updatedCZKeys_involutive : Function.Involutive cvqcPrivate2_updatedCZKeys := by
  rintro ⟨x, t, y, u⟩
  have zeroDouble (a : ZMod 2) : 4 * (a.val : ZMod 8) + 4 * (a.val : ZMod 8) = 0 := by
    rw [← add_mul, show (4 + 4 : ZMod 8) = 0 by decide, zero_mul]
  simp only [cvqcPrivate2_updatedCZKeys, updateCZ, add_assoc, zeroDouble, add_zero]

/-- The CZ key update exchanges uniform keys with uniform keys. -/
def updateCZEquiv : cvqcPrivate2_TwoPadKeys ≃ cvqcPrivate2_TwoPadKeys where
  toFun := cvqcPrivate2_updatedCZKeys
  invFun := cvqcPrivate2_updatedCZKeys
  left_inv := cvqcPrivate2_updatedCZKeys_involutive
  right_inv := cvqcPrivate2_updatedCZKeys_involutive

private def cvqcPrivate2_signOnExponent (x : ZMod 2) (a : ZMod 8) : ZMod 8 := if x = 0 then a else -a

private theorem cvqcPrivate2_signOnExponent_self (x : ZMod 2) (a : ZMod 8) :
    cvqcPrivate2_signOnExponent x (cvqcPrivate2_signOnExponent x a) = a := by
  by_cases hx : x = 0 <;> simp [cvqcPrivate2_signOnExponent, hx]

/-- The public masked `T` exponent in the ciphertext teleportation protocol of Section 4. -/
def teleportInstruction (c : ZMod 8) (x : ZMod 2) (t : ZMod 8) (r : ZMod 2) : ZMod 8 :=
  cvqcPrivate2_signOnExponent x (c - t + 4 * (r.val : ZMod 8))

private def cvqcPrivate2_recoverInstructionKey (c : ZMod 8) (x : ZMod 2) (r : ZMod 2) (δ : ZMod 8) : ZMod 8 :=
  c + 4 * (r.val : ZMod 8) - cvqcPrivate2_signOnExponent x δ

private theorem cvqcPrivate2_recover_teleportInstruction (c : ZMod 8) (x : ZMod 2) (t : ZMod 8) (r : ZMod 2) :
    cvqcPrivate2_recoverInstructionKey c x r (teleportInstruction c x t r) = t := by
  unfold cvqcPrivate2_recoverInstructionKey teleportInstruction
  rw [cvqcPrivate2_signOnExponent_self]
  ring

private theorem cvqcPrivate2_teleportInstruction_recover (c : ZMod 8) (x r : ZMod 2) (δ : ZMod 8) :
    teleportInstruction c x (cvqcPrivate2_recoverInstructionKey c x r δ) r = δ := by
  unfold cvqcPrivate2_recoverInstructionKey teleportInstruction
  rw [show c - (c + 4 * (r.val : ZMod 8) - cvqcPrivate2_signOnExponent x δ) + 4 * (r.val : ZMod 8) =
    cvqcPrivate2_signOnExponent x δ by ring, cvqcPrivate2_signOnExponent_self]

/-- With the target exponent fixed, the raw uniform pad keys and verifier mask are in
bijection with the new coordinates. In particular, the public instruction is independent
of the surviving pad and mask bits. -/
def teleportKeyEquiv (c : ZMod 8) :
    cvqcPrivate2_TwoPadKeys × ZMod 2 ≃ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 8 × ZMod 8 :=
  (Equiv.prodCongr updateCZEquiv (Equiv.refl _)).trans
    { toFun := fun p =>
        (p.2, p.1.1, p.1.2.2.1, p.1.2.2.2, teleportInstruction c p.1.1 p.1.2.1 p.2)
      invFun := fun p =>
        ((p.2.1, cvqcPrivate2_recoverInstructionKey c p.2.1 p.1 p.2.2.2.2, p.2.2.1, p.2.2.2.1), p.1)
      left_inv := by
        rintro ⟨⟨x, t, y, u⟩, r⟩
        simp only [cvqcPrivate2_recover_teleportInstruction]
      right_inv := by
        rintro ⟨r, x, y, u, δ⟩
        simp only [cvqcPrivate2_teleportInstruction_recover] }

/-- The key update that consumes the decoded outcome also preserves uniform keys. -/
def teleportOutputKeyEquiv (β : ZMod 2) : (ZMod 2 × ZMod 8) ≃ (ZMod 2 × ZMod 8) where
  toFun := fun p => (p.1 + β, cvqcPrivate2_signOnExponent β p.2)
  invFun := fun p => (p.1 - β, cvqcPrivate2_signOnExponent β p.2)
  left_inv := by rintro ⟨x, t⟩; simp [cvqcPrivate2_signOnExponent_self]
  right_inv := by rintro ⟨x, t⟩; simp [cvqcPrivate2_signOnExponent_self]

private theorem cvqcPrivate2_bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by decide +revert

private theorem cvqcPrivate2_hadamard_mul_Z : hadamard * pauliZ = pauliX * hadamard := by
  ext i j
  cases i <;> cases j <;> simp [hadamard, pauliX, pauliZ, Matrix.mul_apply]

private theorem cvqcPrivate2_hadamard_mul_X : hadamard * pauliX = pauliZ * hadamard := by
  ext i j
  cases i <;> cases j <;> simp [hadamard, pauliX, pauliZ, Matrix.mul_apply]

private theorem cvqcPrivate2_pauliZ_mul_X : pauliZ * pauliX = (-1 : ℂ) • (pauliX * pauliZ) := by
  ext i j
  cases i <;> cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply]

private theorem cvqcPrivate2_hadamard_shift (c : ZMod 8) (r : ZMod 2) :
    hadamard * gateT ^ (4 * (r.val : ZMod 8) + c).val =
      pauliX ^ r.val * (hadamard * gateT ^ c.val) := by
  rcases cvqcPrivate2_bit_cases r with rfl | rfl
  · simp
  · simp only [ZMod.val_one, Nat.cast_one, mul_one, pow_one]
    rw [gateT_pow_add, show (4 : ZMod 8).val = 4 from rfl, gateT_pow_four_eq_pauliZ,
      ← Matrix.mul_assoc, cvqcPrivate2_hadamard_mul_Z, Matrix.mul_assoc]

private theorem cvqcPrivate2_pauliZ_mul_X_pow (r : ZMod 2) : pauliZ * pauliX ^ r.val =
    ((-1 : ℂ) ^ r.val) • (pauliX ^ r.val * pauliZ) := by
  rcases cvqcPrivate2_bit_cases r with rfl | rfl
  · simp
  · simpa only [ZMod.val_one, pow_one] using cvqcPrivate2_pauliZ_mul_X

/-- The masked phase command leaves the measured wire with a Pauli pad. This is the
single-qubit operator identity in the uniformity-preserving teleportation lemma. -/
theorem teleportInstruction_pad (c t : ZMod 8) (x r : ZMod 2) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (hadamard * gateT ^ (teleportInstruction c x t r).val) * padXT x t =
        ω • (pauliX ^ r.val * pauliZ ^ x.val * (hadamard * gateT ^ c.val)) := by
  rcases cvqcPrivate2_bit_cases x with rfl | rfl
  · let δ := teleportInstruction c 0 t r
    have hδ : δ + t = 4 * (r.val : ZMod 8) + c := by
      simp only [δ, teleportInstruction, cvqcPrivate2_signOnExponent, if_true]
      ring
    refine ⟨1, norm_one, ?_⟩
    simp only [padXT, ZMod.val_zero, pow_zero, Matrix.one_mul, Matrix.mul_one, one_smul]
    change hadamard * gateT ^ δ.val * gateT ^ t.val = _
    rw [Matrix.mul_assoc, ← gateT_pow_add, hδ, cvqcPrivate2_hadamard_shift]
  · let δ := teleportInstruction c 1 t r
    have hδ : t - δ = 4 * (r.val : ZMod 8) + c := by
      simp only [δ, teleportInstruction, cvqcPrivate2_signOnExponent, one_ne_zero, if_false]
      ring
    obtain ⟨ω, hω, hMove⟩ := gateT_mul_pauliX δ t
    refine ⟨ω * (-1 : ℂ) ^ r.val, by simp [norm_pow, hω], ?_⟩
    simp only [padXT, ZMod.val_one, pow_one]
    change hadamard * gateT ^ δ.val * (pauliX * gateT ^ t.val) = _
    rw [Matrix.mul_assoc hadamard, ← Matrix.mul_assoc (gateT ^ δ.val), hMove, Matrix.mul_smul,
      ← Matrix.mul_assoc hadamard, cvqcPrivate2_hadamard_mul_X, Matrix.mul_assoc, hδ, cvqcPrivate2_hadamard_shift,
      ← Matrix.mul_assoc pauliZ, cvqcPrivate2_pauliZ_mul_X_pow, Matrix.smul_mul, smul_smul]

/-- The raw teleportation identity (Section 4). The branch `b` has amplitude `1/√2`
relative to the byproduct-corrected single-qubit evolution. -/
theorem teleport_before_measurement (c : ZMod 8) (ψ : Bool → ℂ) :
    (((hadamard * gateT ^ c.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ) *ᵥ
      (fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2) =
    fun p : Bool × Bool => ((Real.sqrt 2 : ℂ)⁻¹) *
      ((pauliX ^ p.1.toNat * (hadamard * gateT ^ c.val)) *ᵥ ψ) p.2 := by
  funext ⟨b, q⟩
  cases b <;> cases q <;>
    simp [hadamard, gateT, Matrix.diagonal_pow, pauliZ, pauliX, controlled, equatorialState,
      Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_prod_type] <;> ring

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PhaseTransport


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

/-- An eighth-root Fourier character on the private equatorial label. -/
noncomputable def equatorCharacter (ν u : ZMod 8) : ℂ := eighthRoot ^ (ν * u).val

def equatorParity (ν : ZMod 8) : ZMod 2 := (ν.val : ZMod 2)

theorem equatorCharacter_add (ν a b : ZMod 8) :
    equatorCharacter ν (a + b) = equatorCharacter ν a * equatorCharacter ν b := by
  simp only [equatorCharacter, mul_add, eighthRoot_pow_add]

theorem norm_equatorCharacter (ν a : ZMod 8) : ‖equatorCharacter ν a‖ = 1 := by
  simp [equatorCharacter, norm_pow, eighthRoot_norm]

theorem equatorCharacter_four (ν : ZMod 8) (x : ZMod 2) :
    equatorCharacter ν (4 * (x.val : ZMod 8)) = PauliBinary.sign (equatorParity ν * x) := by
  have h : (ν * (4 * (x.val : ZMod 8))).val = if equatorParity ν * x = 0 then 0 else 4 := by
    decide +revert
  rw [equatorCharacter, h]
  by_cases hd : equatorParity ν * x = 0 <;> simp [PauliBinary.sign, hd, eighthRoot_four]

private theorem cvqcPrivate3_shift_four_twice (ν : ZMod 8) (x : ZMod 2) :
    equatorCharacter ν (-(4 * (x.val : ZMod 8))) = PauliBinary.sign (equatorParity ν * x) := by
  have h : -(4 * (x.val : ZMod 8)) = 4 * (x.val : ZMod 8) := by decide +revert
  rw [h, equatorCharacter_four]

/-- The ciphertext CZ changes the neighboring equatorial character by the
binary gauge sign on the other wire. -/
theorem equatorCharacter_CZ_update (ν t : ZMod 8) (x y : ZMod 2) :
    equatorCharacter ν (equatorPadExponent x t) =
      equatorCharacter ν (equatorPadExponent x (t + 4 * (y.val : ZMod 8))) *
        PauliBinary.sign (equatorParity ν * y) := by
  have h : equatorPadExponent x t = equatorPadExponent x (t + 4 * (y.val : ZMod 8)) -
      4 * (y.val : ZMod 8) := by decide +revert
  rw [h, sub_eq_add_neg, equatorCharacter_add, cvqcPrivate3_shift_four_twice]

/-- The unmasked phase remaining at an output after the public pad-downgrade command. -/
theorem equatorCharacter_downgrade (ν t : ZMod 8) (x : ZMod 2) :
    equatorCharacter ν (equatorPadExponent x t) =
      equatorCharacter ν (-(downgradeCommand x t).val) *
        PauliBinary.sign (equatorParity ν * downgradePhase x t) := by
  have h : equatorPadExponent x t =
      -(downgradeCommand x t).val + 4 * ((downgradePhase x t).val : ZMod 8) := by
    decide +revert
  rw [h, equatorCharacter_add, equatorCharacter_four]

/-- The even and odd parts of the phase at the intended measurement angle. They are
the cosine and the imaginary sine, expressed using the same eighth-root characters. -/
noncomputable def angleComponent (ν γ : ZMod 8) (oddPart : Bool) : ℂ :=
  if oddPart then (equatorCharacter ν γ - equatorCharacter ν (-γ)) / 2
  else (equatorCharacter ν γ + equatorCharacter ν (-γ)) / 2

theorem norm_angleComponent_le_one (ν γ : ZMod 8) (oddPart : Bool) : ‖angleComponent ν γ oddPart‖ ≤ 1 := by
  cases oddPart
  · have h := norm_add_le (equatorCharacter ν γ) (equatorCharacter ν (-γ))
    rw [norm_equatorCharacter, norm_equatorCharacter] at h
    simp only [angleComponent, if_false, Bool.false_eq_true, norm_div, Complex.norm_ofNat]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith)
  · have h := norm_sub_le (equatorCharacter ν γ) (equatorCharacter ν (-γ))
    rw [norm_equatorCharacter, norm_equatorCharacter] at h
    simp only [angleComponent, if_true, norm_div, Complex.norm_ofNat]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith)

private theorem cvqcPrivate3_angleComponent_signed (ν γ : ZMod 8) (x : ZMod 2) :
    equatorCharacter ν (equatorPadExponent x γ) =
      angleComponent ν γ false + PauliBinary.sign x * angleComponent ν γ true := by
  by_cases h : x = 0 <;> simp [equatorPadExponent, PauliBinary.sign, angleComponent, h] <;> ring

/-- The public measurement instruction isolates the two possible secret signs. -/
theorem equatorCharacter_measurement (ν γ t : ZMod 8) (x r : ZMod 2) :
    equatorCharacter ν (equatorPadExponent x t) =
      equatorCharacter ν (-teleportInstruction γ x t r) * PauliBinary.sign (equatorParity ν * r) *
        (angleComponent ν γ false + PauliBinary.sign x * angleComponent ν γ true) := by
  have h : equatorPadExponent x t =
      (-teleportInstruction γ x t r + 4 * (r.val : ZMod 8)) + equatorPadExponent x γ := by decide +revert
  rw [h, equatorCharacter_add, equatorCharacter_add, equatorCharacter_four, cvqcPrivate3_angleComponent_signed]

/-- The two Pauli insertions used at measurement. Their choice depends on the Fourier
index, so they can be assigned to the copy before any private keys are chosen. -/
def anglePauli (ν : ZMod 8) (oddPart : Bool) : Matrix Bool Bool ℂ :=
  if equatorParity ν = 0 then if oddPart then pauliX else 1
  else if oddPart then pauliY else pauliZ

def measurementPauliPad (r x : ZMod 2) : Matrix Bool Bool ℂ :=
  pauliX ^ r.val * pauliZ ^ x.val

theorem anglePauli_gauge (ν : ZMod 8) (oddPart : Bool) (r x : ZMod 2) :
    anglePauli ν oddPart * measurementPauliPad r x * anglePauli ν oddPart =
      (PauliBinary.sign (equatorParity ν * r) * (if oddPart then PauliBinary.sign x else 1)) • measurementPauliPad r x := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hParity : equatorParity ν with p
  rcases h p with hp | hp <;> rcases h r with rfl | rfl <;> rcases h x with rfl | rfl <;>
    cases oddPart <;> ext i j <;> cases i <;> cases j <;>
    simp [anglePauli, hParity, hp, measurementPauliPad, PauliBinary.sign, ZMod.val_one,
      pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.I_mul_I]

/-- The selected angle character is absorbed into two local plaintext contributions.
This is the Section 13 identity on arbitrary outer and local operators, with the public
phase assigned to the outer side and the two bounded angle coefficients to the local side. -/
theorem equatorCharacter_absorbed_at_measurement {B C : Type*}
    (ν γ t : ZMod 8) (x r : ZMod 2) (A : Matrix B Bool ℂ) (L : Matrix Bool C ℂ) :
    let P := measurementPauliPad r x
    let κ := equatorCharacter ν (-teleportInstruction γ x t r)
    equatorCharacter ν (equatorPadExponent x t) • (A * P * L) =
      (κ • (A * anglePauli ν false)) * P * (angleComponent ν γ false • (anglePauli ν false * L)) +
      (κ • (A * anglePauli ν true)) * P * (angleComponent ν γ true • (anglePauli ν true * L)) := by
  let P := measurementPauliPad r x
  let κ := equatorCharacter ν (-teleportInstruction γ x t r)
  have hPart (u : Bool) :
      (κ • (A * anglePauli ν u)) * P * (angleComponent ν γ u • (anglePauli ν u * L)) =
        (κ * angleComponent ν γ u * (PauliBinary.sign (equatorParity ν * r) *
          (if u then PauliBinary.sign x else 1))) • (A * P * L) := by
    let Q := anglePauli ν u
    have h := anglePauli_gauge ν u r x
    change Q * P * Q = _ at h
    change (κ • (A * Q)) * P * (angleComponent ν γ u • (Q * L)) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show A * Q * P * (Q * L) = A * (Q * P * Q) * L by simp only [Matrix.mul_assoc],
      h, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    ring
  change _ = (κ • (A * anglePauli ν false)) * P * (angleComponent ν γ false • (anglePauli ν false * L)) +
      (κ • (A * anglePauli ν true)) * P * (angleComponent ν γ true • (anglePauli ν true * L))
  rw [hPart false, hPart true, equatorCharacter_measurement, ← add_smul]
  simp only [Bool.false_eq_true, if_false, if_true, mul_one, κ]
  congr 1
  ring

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FiniteStateReadout


set_option autoImplicit false

namespace QSampVerif.FiniteStateReadout

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open Steane.UnaryTM2

private inductive cvqcPrivate4_Stack | input | output
  deriving DecidableEq

private instance cvqcPrivate4_instFintypeStack : Fintype cvqcPrivate4_Stack where
  elems := {.input, .output}
  complete k := by cases k <;> decide

variable {S : Type} [Fintype S] [DecidableEq S]

private def cvqcPrivate4_store (input output : Str) : Stacks cvqcPrivate4_Stack
  | .input => input
  | .output => output

private def cvqcPrivate4_live (state : S) (input : Str) : Cfg cvqcPrivate4_Stack S := cfg state (cvqcPrivate4_store input [])
private def cvqcPrivate4_done (output : Str) : Cfg cvqcPrivate4_Stack S := ⟨none, none, cvqcPrivate4_store [] output⟩

private def cvqcPrivate4_program (advance : S → Bool → S) (answer : S → Str) (state : S) : Stmt cvqcPrivate4_Stack S :=
  onPop .input (fun bit => jump (advance state bit))
    (write ((answer state).reverse.map fun bit => (cvqcPrivate4_Stack.output, bit)) (.load (fun _ => none) .halt))

private def cvqcPrivate4_stepMore (advance : S → Bool → S) (answer : S → Str) (state : S) (bit : Bool) (rest : Str) :
    EvalsToInTime (TM2.step (cvqcPrivate4_program advance answer)) (cvqcPrivate4_live state (bit :: rest))
      (some (cvqcPrivate4_live (advance state bit) rest)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate4_program advance answer state) none _) = _
  rw [cvqcPrivate4_program, stepAux_onPop]
  simp [cvqcPrivate4_live, cvqcPrivate4_store, stepAux_jump, cfg]
  funext k
  cases k <;> rfl

private def cvqcPrivate4_stepEnd (advance : S → Bool → S) (answer : S → Str) (state : S) :
    EvalsToInTime (TM2.step (cvqcPrivate4_program advance answer)) (cvqcPrivate4_live state []) (some (cvqcPrivate4_done (answer state))) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate4_program advance answer state) none _) = _
  rw [cvqcPrivate4_program, stepAux_onPop]
  simp only [cvqcPrivate4_store]
  rw [stepAux_write]
  unfold cvqcPrivate4_done
  change some (⟨none, none, _⟩ : Cfg cvqcPrivate4_Stack S) = some ⟨none, none, cvqcPrivate4_store [] (answer state)⟩
  apply congrArg (fun data : Stacks cvqcPrivate4_Stack => some (⟨none, none, data⟩ : Cfg cvqcPrivate4_Stack S))
  funext k
  rw [deposit_apply]
  cases k <;> simp [cvqcPrivate4_done, cvqcPrivate4_store, List.filterMap_map, Function.comp_def]

private def cvqcPrivate4_execute (advance : S → Bool → S) (answer : S → Str) (state : S) (input : Str) :
    EvalsToInTime (TM2.step (cvqcPrivate4_program advance answer)) (cvqcPrivate4_live state input)
      (some (cvqcPrivate4_done (answer (input.foldl advance state)))) (input.length + 1) := by
  induction input generalizing state with
  | nil => exact cvqcPrivate4_stepEnd advance answer state
  | cons bit rest ih =>
    simpa only [List.foldl_cons, List.length_cons, Nat.add_comm 1 (rest.length + 1)] using
      thenRun (cvqcPrivate4_stepMore advance answer state bit rest) (ih (advance state bit))

/-- A fixed finite-state scan with a finite terminal readout is a
polynomial-time string function. -/
theorem polytime (advance : S → Bool → S) (answer : S → Str) (start : S) :
    PolyTimeComputable (fun input : Str => answer (input.foldl advance start)) := by
  let out (input : Str) := answer (input.foldl advance start)
  have hClock (input : Str) :
      ∃ t ≤ (input.length + 1)^1, ∃ cf : Cfg cvqcPrivate4_Stack S,
        (flip bind (TM2.step (cvqcPrivate4_program advance answer)))^[t+1] (some (cvqcPrivate4_live start input)) = some cf ∧
          cf.l = none ∧ cf.stk .output = out input := by
    have hRun := cvqcPrivate4_execute advance answer start input
    have hp : hRun.steps ≠ 0 := by
      intro hz
      have he := hRun.evals_in_steps
      rw [hz] at he
      cases congrArg (fun cf : Cfg cvqcPrivate4_Stack S => cf.l) (Option.some.inj he)
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have he := hRun.evals_in_steps
    rw [ht] at he
    refine ⟨t, ?_, cvqcPrivate4_done (out input), he, rfl, rfl⟩
    simp only [pow_one]
    exact (Nat.le_succ _).trans (ht ▸ hRun.steps_le_m)
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate4_Stack) (Γ := fun _ => Bool) .input .output (cvqcPrivate4_program advance answer) start 1 1 none
    (Equiv.refl Bool) (Equiv.refl Bool) id out (by
      intro input
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate4_Stack => ([] : Str)) .input input = cvqcPrivate4_store input [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate4_live, cfg, hInit, id_eq] using hClock input)
  have he : f = out := funext hs
  rw [he] at hf
  exact hf

private abbrev cvqcPrivate4_Prefix (cap : ℕ) := {p : Str // p.length ≤ cap}

private noncomputable instance cvqcPrivate4_instFintypePrefix (cap : ℕ) : Fintype (cvqcPrivate4_Prefix cap) := by
  let pack (p : cvqcPrivate4_Prefix cap) (i : Fin cap) := p.val[i.val]?
  refine Fintype.ofInjective pack ?_
  intro left right he
  apply Subtype.ext
  apply List.ext_getElem?
  intro j
  by_cases h : j < cap
  · exact congrFun he (⟨j, h⟩ : Fin cap)
  · rw [List.getElem?_eq_none (left.property.trans (Nat.le_of_not_gt h)),
      List.getElem?_eq_none (right.property.trans (Nat.le_of_not_gt h))]

private def cvqcPrivate4_addPrefix {cap : ℕ} (p : cvqcPrivate4_Prefix cap) (b : Bool) : cvqcPrivate4_Prefix cap :=
  if h : (p.val ++ [b]).length ≤ cap then ⟨p.val ++ [b], h⟩ else p

private theorem cvqcPrivate4_fold_addPrefix {cap : ℕ} (p : cvqcPrivate4_Prefix cap) (input : Str)
    (h : p.val.length + input.length ≤ cap) :
    (input.foldl cvqcPrivate4_addPrefix p).val = p.val ++ input := by
  induction input generalizing p with
  | nil => simp
  | cons bit input ih =>
    have hHead : (p.val ++ [bit]).length ≤ cap := by simp at h ⊢; omega
    rw [List.foldl_cons, cvqcPrivate4_addPrefix, dif_pos hHead, ih]
    · simp
    · simp only [List.length_append, List.length_singleton] at *
      simp only [List.length_cons] at h
      omega

/-- An arbitrary function on strings of a fixed bounded length has a
polynomial-time realization on that domain. -/
theorem bounded_polytime (cap : ℕ) (answer : Str → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ w, w.length ≤ cap → f w = answer w := by
  let start : cvqcPrivate4_Prefix cap := ⟨[], Nat.zero_le cap⟩
  refine ⟨fun w => answer (w.foldl cvqcPrivate4_addPrefix start).val, polytime cvqcPrivate4_addPrefix (fun p => answer p.val) start, ?_⟩
  intro w hw
  change answer (w.foldl cvqcPrivate4_addPrefix start).val = answer w
  rw [cvqcPrivate4_fold_addPrefix start w (by simpa [start] using hw)]
  rfl

end QSampVerif.FiniteStateReadout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeControlledSwap


set_option autoImplicit false

namespace QSampVerif.NativeControlledGates

open QAlgorithms QAlgorithms.Complexity

/-- Native controlled swap on three distinct wires. -/
def controlledSwap {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) : List (Instr n) :=
  [.cnot a b hab] ++ toffoli control b a hcb hca hab.symm ++ [.cnot a b hab]

theorem controlledSwap_length {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) : (controlledSwap control a b hca hcb hab).length = 39 := by
  simp [controlledSwap, toffoli_length]

/-- Swap the two wire values on the selected fiber. -/
def controlledSwapBasis {n : ℕ} (control a b : Fin n) (x : Qubits n) : Qubits n :=
  if x control then Function.update (Function.update x a (x b)) b (x a) else x

private theorem cvqcPrivate5_run_word_append {n : ℕ} (l r : List (Instr n)) (ψ : QState n) :
    runLayer (l ++ r) ψ = runLayer r (runLayer l ψ) := List.foldl_append ..

private theorem cvqcPrivate5_run_single_controlledSwap_cnot {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (ψ : QState n) (x : Qubits n) :
    runLayer [.cnot a b hab] ψ x = ψ (Function.update x b (xor (x b) (x a))) := rfl

/-- The controlled swap acts coherently on an arbitrary amplitude vector. -/
theorem run_controlledSwap {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) (ψ : QState n) (x : Qubits n) :
    runLayer (controlledSwap control a b hca hcb hab) ψ x =
      ψ (controlledSwapBasis control a b x) := by
  simp only [controlledSwap, cvqcPrivate5_run_word_append, cvqcPrivate5_run_single_controlledSwap_cnot, run_toffoli]
  apply congrArg ψ
  funext i
  simp only [Function.update_of_ne hcb,
    Function.update_of_ne hab, Function.update_of_ne hab.symm, Function.update_self]
  by_cases ha : i = a
  · subst i
    simp only [Function.update_of_ne hab, Function.update_self]
    cases hc : x control <;> cases hx : x a <;> cases hy : x b <;>
      simp [controlledSwapBasis, hc, hx, hy, Function.update_of_ne hab]
  · by_cases hb : i = b
    · subst i
      simp only [Function.update_self]
      cases hc : x control <;> cases hx : x a <;> cases hy : x b <;>
        simp [controlledSwapBasis, hc, hx, hy]
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb, controlledSwapBasis]
      split <;> simp [Function.update_of_ne ha, Function.update_of_ne hb]


theorem controlledSwapBasis_left {n : ℕ} (control a b : Fin n) (hab : a ≠ b) (x : Qubits n) :
    controlledSwapBasis control a b x a = if x control then x b else x a := by
  by_cases h : x control <;> simp [controlledSwapBasis, h, Function.update_of_ne hab]

theorem controlledSwapBasis_right {n : ℕ} (control a b : Fin n) (x : Qubits n) :
    controlledSwapBasis control a b x b = if x control then x a else x b := by
  by_cases h : x control <;> simp [controlledSwapBasis, h]

theorem controlledSwapBasis_off {n : ℕ} (control a b : Fin n) (x : Qubits n) (i : Fin n)
    (hia : i ≠ a) (hib : i ≠ b) : controlledSwapBasis control a b x i = x i := by
  by_cases h : x control <;> simp [controlledSwapBasis, h, Function.update_of_ne hia, Function.update_of_ne hib]

theorem controlledSwapBasis_involutive {n : ℕ} (control a b : Fin n) (hca : control ≠ a)
    (hcb : control ≠ b) (hab : a ≠ b) : Function.Involutive (controlledSwapBasis control a b) := by
  intro x
  funext i
  have hc := controlledSwapBasis_off control a b x control hca hcb
  by_cases hia : i = a
  · subst i
    rw [controlledSwapBasis_left _ _ _ hab, hc, controlledSwapBasis_right,
      controlledSwapBasis_left _ _ _ hab]
    cases x control <;> rfl
  · by_cases hib : i = b
    · subst i
      rw [controlledSwapBasis_right, hc, controlledSwapBasis_left _ _ _ hab, controlledSwapBasis_right]
      cases x control <;> rfl
    · rw [controlledSwapBasis_off _ _ _ _ _ hia hib, controlledSwapBasis_off _ _ _ _ _ hia hib]

end QSampVerif.NativeControlledGates

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FixedSecretControlledSwap


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

def secretControlPhaseSlots {n : ℕ} (control : Fin n) (enable : Bool) : List (Option (Instr n)) :=
  List.replicate 4 (if enable then some (.t control) else none)

/-- Four public phase slots prepare the control, and the same four slots
undo that phase after the fixed controlled SWAP. -/
def fixedSecretControlledSwap {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) (enable : Bool) : List (Option (Instr n)) :=
  secretControlPhaseSlots control enable ++ [some (.h control)] ++
    (controlledSwap control a b hca hcb hab).map some ++ [some (.h control)] ++ secretControlPhaseSlots control enable

@[simp] theorem fixedSecretControlledSwap_length {n : ℕ} (control a b : Fin n) (hca : control ≠ a)
    (hcb : control ≠ b) (hab : a ≠ b) (enable : Bool) :
    (fixedSecretControlledSwap control a b hca hcb hab enable).length = 49 := by
  simp [fixedSecretControlledSwap,secretControlPhaseSlots,controlledSwap_length]

def secretSwapBasis {n : ℕ} (a b : Fin n) (enable : Bool) (x : Qubits n) : Qubits n :=
  if enable then Function.update (Function.update x a (x b)) b (x a) else x

private noncomputable def cvqcPrivate6_invRootTwo : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹

private theorem cvqcPrivate6_invRootTwo_squares : (2 : ℂ)*cvqcPrivate6_invRootTwo*cvqcPrivate6_invRootTwo = 1 := by
  have hSq : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hNe : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  unfold cvqcPrivate6_invRootTwo
  field_simp
  linear_combination -hSq

private theorem cvqcPrivate6_runControlPhase {n : ℕ} (control : Fin n) (enable : Bool) (ψ : QState n) (x : Qubits n) :
    runLayer ((secretControlPhaseSlots control enable).filterMap id) ψ x =
      (if enable && x control then -1 else 1)*ψ x := by
  cases enable
  · have hNil : ((secretControlPhaseSlots control false).filterMap id) = [] := rfl
    rw [hNil]
    simp [runLayer]
  · change runLayer (List.replicate 4 (.t control)) ψ x = _
    rw [runFourPhaseGates,Bool.true_and]

private theorem cvqcPrivate6_applyControlH {n : ℕ} (control : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.h control).apply ψ x = cvqcPrivate6_invRootTwo * (ψ (Function.update x control false) +
      (if x control then -1 else 1)*ψ (Function.update x control true)) := by
  change apply1 hMat control ψ x = _
  rw [apply1,Fintype.sum_bool]
  cases x control <;> simp [hMat,cvqcPrivate6_invRootTwo] <;> ring

private theorem cvqcPrivate6_prepareSecretControl {n : ℕ} (control : Fin n) (enable : Bool) (ψ : QState n)
    (hPlus : ∀ x bit, ψ (Function.update x control bit) = ψ x) (x : Qubits n) :
    (Instr.h control).apply (runLayer ((secretControlPhaseSlots control enable).filterMap id) ψ) x =
      if x control = enable then (2*cvqcPrivate6_invRootTwo)*ψ x else 0 := by
  rw [cvqcPrivate6_applyControlH,cvqcPrivate6_runControlPhase,cvqcPrivate6_runControlPhase,Function.update_self,Function.update_self,hPlus,hPlus]
  cases enable <;> cases x control <;> simp <;> ring

theorem secretSwapBasis_update_control {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (enable : Bool) (x : Qubits n) (bit : Bool) :
    secretSwapBasis a b enable (Function.update x control bit) = Function.update (secretSwapBasis a b enable x) control bit := by
  cases enable
  · rfl
  · simp only [secretSwapBasis,if_true,Function.update_of_ne hca.symm,Function.update_of_ne hcb.symm]
    funext j
    by_cases h : j = control
    · subst j
      simp [Function.update_of_ne hca,Function.update_of_ne hcb]
    · simp only [Function.update_of_ne h]
      by_cases ha : j = a <;> by_cases hb : j = b <;> simp [Function.update_apply,ha,hb,h]

/-- With the control initially in the plus state, the fixed circuit
effects the requested neighboring swap and restores the control. The
amplitude formula allows arbitrary coherent data and spectators. -/
theorem runFixedSecretControlledSwap {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) (enable : Bool) (ψ : QState n)
    (hPlus : ∀ x bit, ψ (Function.update x control bit) = ψ x) (x : Qubits n) :
    runLayer ((fixedSecretControlledSwap control a b hca hcb hab enable).filterMap id) ψ x =
      ψ (secretSwapBasis a b enable x) := by
  let phase := (secretControlPhaseSlots control enable).filterMap id
  let prepared := (Instr.h control).apply (runLayer phase ψ)
  let swapped := runLayer (controlledSwap control a b hca hcb hab) prepared
  have hFiber (y : Qubits n) : swapped y = if y control = enable then (2*cvqcPrivate6_invRootTwo)*ψ (secretSwapBasis a b enable y) else 0 := by
    change runLayer (controlledSwap control a b hca hcb hab) prepared y = _
    rw [run_controlledSwap]
    dsimp only [prepared,phase]
    rw [cvqcPrivate6_prepareSecretControl control enable ψ hPlus]
    rw [controlledSwapBasis_off _ _ _ _ _ hca hcb]
    split
    · rename_i hy
      simp only [controlledSwapBasis,secretSwapBasis,hy]
    · rfl
  have hUpdate (bit : Bool) : swapped (Function.update x control bit) =
      if bit = enable then (2*cvqcPrivate6_invRootTwo)*ψ (secretSwapBasis a b enable x) else 0 := by
    rw [hFiber,Function.update_self,secretSwapBasis_update_control control a b hca hcb,hPlus]
  have hWord : ((fixedSecretControlledSwap control a b hca hcb hab enable).filterMap id) =
      phase ++ [Instr.h control] ++ controlledSwap control a b hca hcb hab ++ [Instr.h control] ++ phase := by
    simp only [fixedSecretControlledSwap,List.filterMap_append,List.filterMap_cons,id,List.filterMap_some,
      List.filterMap_nil,List.filterMap_map,Function.comp_def]
    rfl
  rw [hWord]
  have hAppend (l r : List (Instr n)) (φ : QState n) : runLayer (l++r) φ = runLayer r (runLayer l φ) := List.foldl_append ..
  simp only [hAppend]
  change runLayer phase ((Instr.h control).apply swapped) x = _
  rw [cvqcPrivate6_runControlPhase,cvqcPrivate6_applyControlH,hUpdate false,hUpdate true]
  let v := ψ (secretSwapBasis a b enable x)
  rw [show ψ (secretSwapBasis a b enable x) = v from rfl]
  cases enable <;> cases x control <;> simp <;>
    linear_combination v * cvqcPrivate6_invRootTwo_squares

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationAccept


set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity

/-- Approximate zero and plus states use one logical qubit. The outer two
reports certify the selected stabilizer, and the middle report needs
only valid authentication and decoding. -/
def acceptSingleDistillation (d : Fin 3 → Option Bool) : Prop :=
  d 0 = some false ∧ (d 1).isSome ∧ d 2 = some false

/-- Each consumed copy of an EPR or Hadamard pair must have valid equal
logical outcomes, in the appropriate public measurement bases. -/
def acceptPairDistillation (d : Fin 3 → Fin 2 → Option Bool) : Prop :=
  ∀ j, (d j 0).isSome ∧ d j 0 = d j 1

def fixedOptionWord (o : Option Bool) : Str := [o.isSome,o.getD false]

private def cvqcPrivate7_readFixedOption (w : Str) (first : ℕ) : Option Bool :=
  if w.getD first false then some (w.getD (first+1) false) else none

private theorem cvqcPrivate7_readFixedOption_app (w : Str) (o : Option Bool) :
    cvqcPrivate7_readFixedOption (fixedOptionWord o ++ w) 0 = o := by cases o <;> rfl

private theorem cvqcPrivate7_readFixedOption_table (os : List (Option Bool)) (n : ℕ) (hn : n < os.length) :
    cvqcPrivate7_readFixedOption (os.flatMap fixedOptionWord) (2*n) = os[n] := by
  induction os generalizing n with
  | nil => simp at hn
  | cons o os ih =>
    cases n with
    | zero => exact cvqcPrivate7_readFixedOption_app _ o
    | succ n =>
      have h : n < os.length := by simpa using hn
      rw [List.flatMap_cons]
      have h' (i : ℕ) : (fixedOptionWord o ++ os.flatMap fixedOptionWord).getD (2+i) false =
          (os.flatMap fixedOptionWord).getD i false := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp [fixedOptionWord]),
          show (fixedOptionWord o).length = 2 from rfl,Nat.add_sub_cancel_left,List.getD_eq_getElem?_getD]
      unfold cvqcPrivate7_readFixedOption
      rw [show 2*(n+1) = 2+2*n by omega,show 2+2*n+1 = 2+(2*n+1) by omega,h',h']
      exact ih n h

/-- Fixed-width checked decoder outcomes, in the three measured copy
positions and the original order of the registers in each copy. -/
def singleDistillationReportWord (d : Fin 3 → Option Bool) : Str :=
  false :: (List.ofFn d).flatMap fixedOptionWord

def pairDistillationReportWord (d : Fin 3 → Fin 2 → Option Bool) : Str :=
  true :: (List.ofFn fun i : Fin (3*2) => d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).flatMap fixedOptionWord

private theorem cvqcPrivate7_readSingleDistillation (d : Fin 3 → Option Bool) (i : Fin 3) :
    cvqcPrivate7_readFixedOption (singleDistillationReportWord d) (1+2*i.val) = d i := by
  have hi : i.val < (List.ofFn d).length := by simp
  simp only [cvqcPrivate7_readFixedOption,singleDistillationReportWord,show 1+2*i.val = 2*i.val+1 by omega,List.getD_cons_succ]
  change cvqcPrivate7_readFixedOption ((List.ofFn d).flatMap fixedOptionWord) (2*i.val) = _
  rw [cvqcPrivate7_readFixedOption_table _ _ hi,List.getElem_ofFn]

private theorem cvqcPrivate7_readPairDistillation (d : Fin 3 → Fin 2 → Option Bool) (i : Fin 3) (q : Fin 2) :
    cvqcPrivate7_readFixedOption (pairDistillationReportWord d) (1+2*(2*i.val+q.val)) = d i q := by
  let a : Fin (3*2) := finProdFinEquiv (i,q)
  have ha : a.val = 2*i.val+q.val := by change q.val+2*i.val = _; omega
  have h : a.val < (List.ofFn fun j : Fin (3*2) => d (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).length := by simp
  rw [← ha]
  simp only [cvqcPrivate7_readFixedOption,pairDistillationReportWord,show 1+2*a.val = 2*a.val+1 by omega,List.getD_cons_succ]
  change cvqcPrivate7_readFixedOption ((List.ofFn fun j : Fin (3*2) => d (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).flatMap
    fixedOptionWord) (2*a.val) = _
  rw [cvqcPrivate7_readFixedOption_table _ _ h,List.getElem_ofFn,show finProdFinEquiv.symm a = (i,q) from Equiv.symm_apply_apply ..]

open Classical in
/-- Check the Section 7 logical support after the individual physical
trap and syndrome readouts, including the missing-outcome cases. -/
theorem distillationSupport_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    (∀ d : Fin 3 → Option Bool, f (singleDistillationReportWord d) = [decide (acceptSingleDistillation d)]) ∧
    (∀ d : Fin 3 → Fin 2 → Option Bool, f (pairDistillationReportWord d) = [decide (acceptPairDistillation d)]) := by
  let answer (w : Str) :=
    if w.getD 0 false then [decide (acceptPairDistillation (fun i q => cvqcPrivate7_readFixedOption w (1+2*(2*i.val+q.val))))]
    else [decide (acceptSingleDistillation (fun i => cvqcPrivate7_readFixedOption w (1+2*i.val)))]
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 13 answer
  have hSize (os : List (Option Bool)) : (os.flatMap fixedOptionWord).length = 2*os.length := by
    induction os with
    | nil => rfl
    | cons o os ih =>
      simp only [List.flatMap_cons,List.length_append,fixedOptionWord,List.length_cons,List.length_nil,ih]
      omega
  refine ⟨f,hf,?_,?_⟩
  · intro d
    rw [h _ (by simp only [singleDistillationReportWord,List.length_cons,hSize,List.length_ofFn]; decide)]
    have hRead : (fun i : Fin 3 => cvqcPrivate7_readFixedOption (singleDistillationReportWord d) (1+2*i.val)) = d :=
      funext (cvqcPrivate7_readSingleDistillation d)
    simp only [answer,show (singleDistillationReportWord d).getD 0 false = false from rfl,Bool.false_eq_true,if_false,hRead]
  · intro d
    rw [h _ (by simp only [pairDistillationReportWord,List.length_cons,hSize,List.length_ofFn]; decide)]
    have hRead : (fun (i : Fin 3) (q : Fin 2) => cvqcPrivate7_readFixedOption (pairDistillationReportWord d) (1+2*(2*i.val+q.val))) = d :=
      funext fun i => funext (cvqcPrivate7_readPairDistillation d i)
    simp only [answer,show (pairDistillationReportWord d).getD 0 false = true from rfl,if_true,hRead]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeTicketInterval


set_option autoImplicit false

namespace QSampVerif.ReversibleBitGate

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Exact native Clifford+T semantics of the placed reversible Boolean
comparison. Only the specified auxiliary wire is initialized. -/
theorem run_nativeCompileReal_basis {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (hz : ∀ i, w i ≠ zero) (ha : ∀ i, w i ≠ spare) (hza : zero ≠ spare)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m)
    (hValid : ∀ g ∈ gates, g.Valid) (x : Qubits n) (hx : x zero = false) :
    runLayered (nativeLayeredWord (compileReal w zero spare gates)) (basisAmplitudes x) =
      basisAmplitudes (runPlaced w zero gates x) := by
  let word := compileReal w zero spare gates
  let y := runPlaced w zero gates x
  let ψ := runLayered (nativeLayeredWord word) (basisAmplitudes x)
  let xf : Qubits n → ℝ := fun z => if z = x then 1 else 0
  have hy : y zero = false := (runPlaced_outside w zero zero hz gates hRange x).trans hx
  have hNative : runLayered (nativeLayeredWord word) (fun z => (xf z : ℂ)) =
      fun z => (RealInstr.evalWord word xf z : ℂ) :=
    runLayered_nativeLayeredWord word (compileReal_distinct w zero spare hz ha hza gates hRange hValid) xf
  have hCast : (fun z => (xf z : ℂ)) = basisAmplitudes x := by
    funext z
    by_cases h : z = x <;> simp [xf, basisAmplitudes, h]
  rw [hCast] at hNative
  have hOne : ψ y = 1 := by
    change runLayered (nativeLayeredWord word) (basisAmplitudes x) y = 1
    rw [hNative]
    change (RealInstr.evalWord (compileReal w zero spare gates) xf y : ℂ) = 1
    have hRev : runPlaced w zero gates.reverse y = x :=
      runPlaced_reverse_after w zero gates hRange hValid x
    rw [compileReal_eval w zero spare hz ha hza gates hRange hValid xf y hy, hRev]
    simp [xf]
  have hSum : (∑ z, ‖ψ z‖ ^ 2) = 1 := by
    change (∑ z, ‖runLayered (nativeLayeredWord word) (basisAmplitudes x) z‖ ^ 2) = 1
    rw [runLayered_preserves_born_weight]
    have hAt (z : Qubits n) : ‖basisAmplitudes x z‖ ^ 2 = if z = x then (1 : ℝ) else 0 := by
      by_cases h : z = x <;> simp [basisAmplitudes, h]
    simp_rw [hAt]
    simp
  have hOther (z : Qubits n) (hz' : z ≠ y) : ψ z = 0 := by
    have hErase := Finset.sum_erase_add (Finset.univ : Finset (Qubits n))
      (fun v => ‖ψ v‖ ^ 2) (Finset.mem_univ y)
    rw [hSum, hOne, norm_one, one_pow] at hErase
    have hEraseZero : (∑ v ∈ (Finset.univ : Finset (Qubits n)).erase y, ‖ψ v‖ ^ 2) = 0 := by
      linarith
    have hLe := Finset.single_le_sum (fun v _ => sq_nonneg ‖ψ v‖)
      (Finset.mem_erase.mpr ⟨hz', Finset.mem_univ z⟩)
    rw [hEraseZero] at hLe
    have hZero : ‖ψ z‖ ^ 2 = 0 := le_antisymm hLe (sq_nonneg _)
    exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hZero))
  funext z
  change ψ z = basisAmplitudes y z
  by_cases h : z = y
  · subst z
    simpa [basisAmplitudes] using hOne
  · simp [basisAmplitudes, h, hOther z h]

/-- The interval comparison records its answer without changing the ticket. -/
private theorem cvqcPrivate8_interval_preserves_ticket (width : ℕ) (lo hi : List Bool) (s : ℕ → Bool)
    (hLo : lo.length = width) (hHi : hi.length = width)
    (hClean : ∀ j, width ≤ j → j ≤ 3 * width + 2 → s j = false)
    (i : ℕ) (hiTicket : i < width) :
    run (intervalFlagGates width lo hi) s i = s i := by
  let low := run (comparePrefixGates width 0 lo) s
  let shift := shiftComparisonScratch width (width + 1)
  let high := run ((comparePrefixGates width 0 hi).map (relabel shift)) low
  have hLowClean (j : ℕ) (_ : 0 < j) (hj : j ≤ lo.length) : s (width + 0 + j) = false :=
    hClean _ (by omega) (by omega)
  have hLowPreserve (j : ℕ) (h : j ≤ width ∨ 2 * width < j) : low j = s j :=
    comparePrefixGates_preserves width 0 lo s (by omega) hLowClean j (by omega)
  have hShift : Function.Injective shift := by
    intro a b he
    change shiftComparisonScratch width (width + 1) a = shiftComparisonScratch width (width + 1) b at he
    simp only [shiftComparisonScratch] at he
    split_ifs at he <;> omega
  have hHighClean (j : ℕ) (_ : 0 < j) (hj : j ≤ hi.length) : (low ∘ shift) (width + 0 + j) = false := by
    change low (shift (width + 0 + j)) = false
    have hLoc : shift (width + 0 + j) = 2 * width + j + 1 := by
      simp only [shift, shiftComparisonScratch, if_neg (by omega : ¬width + 0 + j < width)]
      omega
    rw [hLoc, hLowPreserve _ (Or.inr (by omega))]
    exact hClean _ (by omega) (by omega)
  have hShiftI : shift i = i := by simp [shift, shiftComparisonScratch, hiTicket]
  have hHighI := congrFun (run_relabel shift hShift (comparePrefixGates width 0 hi) low) i
  change high (shift i) = run (comparePrefixGates width 0 hi) (low ∘ shift) i at hHighI
  rw [hShiftI, comparePrefixGates_preserves width 0 hi _ (by omega) hHighClean i (Or.inl (by omega)),
    Function.comp_apply, hShiftI] at hHighI
  rw [intervalFlagGates, run_append, run_append]
  change run _ high i = s i
  have hn₁ : i ≠ 2 * width := by omega
  have hn₂ : i ≠ 3 * width + 2 := by omega
  simp only [run, List.foldl_cons, List.foldl_nil, apply, Function.update_of_ne hn₁, Function.update_of_ne hn₂]
  exact hHighI.trans (hLowPreserve i (Or.inl hiTicket.le))

/-- A native half-open integer interval predicate on a little-endian fair
ticket. The extra high bit is a clean zero. -/
def nativeTicketInterval {n : ℕ} (bits lo hi : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) : Layered n :=
  nativeLayeredWord (compileReal w zero spare
    (intervalFlagGates (bits + 1) (thresholdBits (bits + 1) lo) (thresholdBits (bits + 1) hi)))

theorem nativeTicketInterval_basis {n : ℕ} (bits lo hi : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) (x : Qubits n)
    (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare) (hza : zero ≠ spare) (hZero : x zero = false)
    (loBound : lo ≤ 2 ^ bits) (hiBound : hi ≤ 2 ^ bits)
    (hHigh : restrictBasis w x bits = false)
    (hClean : ∀ j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w x j = false) :
    ∃ y, runLayered (nativeTicketInterval bits lo hi w zero spare) (basisAmplitudes x) = basisAmplitudes y ∧
      y (w ⟨3 * (bits + 1) + 2, by omega⟩) =
        decide (lo ≤ ticketNumber (restrictBasis w x) 0 bits ∧ ticketNumber (restrictBasis w x) 0 bits < hi) ∧
      (∀ j : Fin (bits + 1), y (w ⟨j.val, by omega⟩) = x (w ⟨j.val, by omega⟩)) ∧
      (∀ j : Fin n, (∀ k, w k ≠ j) → y j = x j) := by
  let gates := intervalFlagGates (bits + 1) (thresholdBits (bits + 1) lo) (thresholdBits (bits + 1) hi)
  have hLo := thresholdBits_length (bits + 1) lo
  have hHi := thresholdBits_length (bits + 1) hi
  have hRange (g : ReversibleBitGate) (hg : g ∈ gates) (j : ℕ) (hj : j ∈ g.wires) :
      j < 3 * (bits + 1) + 3 := by
    have h := intervalFlagGates_wires (bits + 1) _ _ hLo.le hHi.le g hg j hj
    omega
  have hValid : ∀ g ∈ gates, g.Valid := intervalFlagGates_valid (bits + 1) _ _ hLo.le hHi.le
  refine ⟨runPlaced w zero gates x, run_nativeCompileReal_basis w zero spare hz ha hza gates hRange hValid x hZero, ?_, ?_, ?_⟩
  · have h := runPlaced_intervalFlag (bits + 1) (thresholdBits (bits + 1) lo) (thresholdBits (bits + 1) hi) w zero x
      hLo hHi (fun j jlo jhi => hClean j jlo jhi)
    have hPow : 2 ^ bits < 2 ^ (bits + 1) := by
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ bits := by positivity
      omega
    rw [thresholdNumber_thresholdBits _ _ (loBound.trans_lt hPow), thresholdNumber_thresholdBits _ _ (hiBound.trans_lt hPow),
      ticketNumber_high_zero _ _ _ (by simp only [Nat.zero_add]; exact hHigh)] at h
    exact h
  · intro j
    have hPlaced := congrFun (runPlaced_restrict w zero gates hRange x) j.val
    have hLocal := cvqcPrivate8_interval_preserves_ticket (bits + 1) _ _ (restrictBasis w x) hLo hHi hClean j.val j.isLt
    rw [hLocal] at hPlaced
    simpa only [restrictBasis, dif_pos (show j.val < 3 * (bits + 1) + 3 by omega)] using hPlaced
  · intro j hj
    exact runPlaced_outside w zero j hj gates hRange x


theorem nativeTicketInterval_valid {n : ℕ} (bits lo hi : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    ∀ l ∈ nativeTicketInterval bits lo hi w zero spare, LayerOk l :=
  nativeLayeredWord_valid _

theorem nativeTicketInterval_numInstr_le {n : ℕ} (bits lo hi : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    numInstr (nativeTicketInterval bits lo hi w zero spare) ≤ 1050 * (8 * (bits + 1) + 3) := by
  let gates := intervalFlagGates (bits + 1) (thresholdBits (bits + 1) lo) (thresholdBits (bits + 1) hi)
  have hWord := compileReal_length w zero spare gates
  have hSize : gates.length ≤ 8 * (bits + 1) + 3 := by
    have h := intervalFlagGates_length (bits + 1) (thresholdBits (bits + 1) lo) (thresholdBits (bits + 1) hi)
    rw [thresholdBits_length, thresholdBits_length] at h
    change gates.length ≤ _ at h
    omega
  have hNative := nativeLayeredWord_numInstr (compileReal w zero spare gates)
  change numInstr (nativeLayeredWord (compileReal w zero spare gates)) ≤ _
  omega

end QSampVerif.ReversibleBitGate

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PreparationComposition


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix ComplexOrder ComplexConjugate

/-- A tensor of the local cross terms in an expansion of the MBQC preparation. -/
noncomputable def copywiseOuterProduct {I : Type*} [Fintype I] {R : I → Type*} [∀ i, Fintype (R i)]
    (a b : ∀ i, EuclideanSpace ℂ (R i)) : Matrix (∀ i, R i) (∀ i, R i) ℂ :=
  Matrix.of fun x y => ∏ i, (a i).ofLp (x i) * star ((b i).ofLp (y i))

/-- A term in the positive decomposition changes only the chosen affected copies. -/
noncomputable def copywisePolarizedVector {I : Type*} [DecidableEq I] {R : I → Type*}
    [∀ i, Fintype (R i)] (U : Finset I) (a b : ∀ i, EuclideanSpace ℂ (R i))
    (zs : U → Fin 4) (i : I) : EuclideanSpace ℂ (R i) :=
  if h : i ∈ U then (2⁻¹ : ℂ) • (a i + zPhase (zs ⟨i, h⟩) • b i) else a i

/-- Tensoring Lemma 13.10 only over the differing copies gives the paper's exact
product polarization. The bounds on the local vector norms survive the expansion. -/
theorem copywiseOuterProduct_polarization {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] (U : Finset I)
    (a b : ∀ i, EuclideanSpace ℂ (R i))
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hAgree : ∀ i, i ∉ U → a i = b i) :
    copywiseOuterProduct a b =
      ∑ zs : U → Fin 4, (∏ i : U, zPhase (zs i)) •
        copywiseOuterProduct (copywisePolarizedVector U a b zs) (copywisePolarizedVector U a b zs) ∧
    ∀ (zs : U → Fin 4) i, ‖copywisePolarizedVector U a b zs i‖ ≤ 1 := by
  constructor
  · ext x y
    let localCross (i : I) : ℂ := (a i).ofLp (x i) * star ((b i).ofLp (y i))
    let localPolar (i : U) (k : Fin 4) : ℂ :=
      let u := (2⁻¹ : ℂ) • (a i + zPhase k • b i)
      zPhase k * (u.ofLp (x i) * star (u.ofLp (y i)))
    let remainder := ∏ i ∈ Finset.univ \ U, localCross i
    have hLocal (i : U) : localCross i = ∑ k, localPolar i k := by
      have h := congrFun (congrFun (vector_polarization (a i) (b i) (ha i) (hb i)).1 (x i)) (y i)
      simpa only [Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
        localCross, localPolar] using h
    change (∏ i, localCross i) = _
    calc
      _ = remainder * ∏ i : U, localCross i := by
        rw [Finset.prod_coe_sort]
        exact (Finset.prod_sdiff (Finset.subset_univ U)).symm
      _ = ∑ zs : U → Fin 4, remainder * ∏ i : U, localPolar i (zs i) := by
        simp_rw [hLocal]
        rw [Fintype.prod_sum, Finset.mul_sum]
      _ = _ := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, copywiseOuterProduct, Matrix.of_apply]
        apply Finset.sum_congr rfl
        intro zs _
        let positive (i : I) : ℂ :=
          let u := copywisePolarizedVector U a b zs i
          u.ofLp (x i) * star (u.ofLp (y i))
        change remainder * (∏ i : U, localPolar i (zs i)) = (∏ i : U, zPhase (zs i)) * ∏ i, positive i
        have hInside (i : U) : localPolar i (zs i) = zPhase (zs i) * positive i := by
          simp only [localPolar, positive, copywisePolarizedVector, dif_pos i.property]
        have hOutside : (∏ i ∈ Finset.univ \ U, positive i) = remainder := by
          apply Finset.prod_congr rfl
          intro i hi
          have hn := (Finset.mem_sdiff.mp hi).2
          simp [positive, localCross, copywisePolarizedVector, hn, ← hAgree i hn]
        simp_rw [hInside]
        rw [Finset.prod_mul_distrib, ← Finset.prod_sdiff (Finset.subset_univ U), hOutside, Finset.prod_coe_sort]
        ring
  · intro zs i
    unfold copywisePolarizedVector
    by_cases h : i ∈ U
    · rw [dif_pos h]
      exact (vector_polarization (a i) (b i) (ha i) (hb i)).2 _
    · simpa only [dif_neg h] using ha i

/-- The absolute coefficients of the product polarization are bounded by `16^d`
when the two terms each affect at most `d` copies. -/
theorem copywisePolarization_coefficient_bound {I : Type*} [DecidableEq I] (S T : Finset I)
    (d : ℕ) (hS : S.card ≤ d) (hT : T.card ≤ d) :
    (∑ zs : (S ∪ T : Finset I) → Fin 4, ‖∏ i, zPhase (zs i)‖) ≤ (16 : ℝ) ^ d := by
  have hCard : (S ∪ T).card ≤ 2 * d := (Finset.card_union_le S T).trans (by omega)
  simp only [norm_prod, norm_zPhase, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  norm_cast
  rw [show 16 = 4 ^ 2 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hCard

/-- Center the accepted output by its own mass times the desired output law. This is
the complex-linear version of the centering used for signed accepted output. -/
def centerAccepted {O : Type*} [Fintype O] (target : O → ℂ) : (O → ℂ) →ₗ[ℂ] (O → ℂ) where
  toFun f x := f x - (∑ y, f y) * target x
  map_add' f g := by
    ext x
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

/-- The sum of the entrywise absolute errors for a finite output alphabet. -/
noncomputable def acceptedL1 {O : Type*} [Fintype O] (f : O → ℂ) : ℝ := ∑ x, ‖f x‖

private theorem cvqcPrivate9_acceptedL1_sum_le {O J : Type*} [Fintype O] [Fintype J] (f : J → O → ℂ) :
    acceptedL1 (∑ j, f j) ≤ ∑ j, acceptedL1 (f j) := by
  unfold acceptedL1
  simp only [Fintype.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _

private theorem cvqcPrivate9_acceptedL1_smul {O : Type*} [Fintype O] (c : ℂ) (f : O → ℂ) :
    acceptedL1 (c • f) = ‖c‖ * acceptedL1 f := by
  simp only [acceptedL1, Pi.smul_apply, norm_smul, Finset.mul_sum]

private theorem cvqcPrivate9_acceptedL1_operatorCross_le {A B O : Type*} [Fintype A] [Fintype B]
    [Fintype O] [DecidableEq A] [DecidableEq B] (F X : Matrix A A ℂ) (K L : Matrix B A ℂ)
    (T : Matrix B B ℂ →ₗ[ℂ] (O → ℂ)) (η : ℝ)
    (hPositive : ∀ M, acceptedL1 (T (M * (Fᴴ * X * F) * Mᴴ)) ≤ 2 * η * refMass (Fᴴ * F) M) :
    acceptedL1 (T (K * (Fᴴ * X * F) * Lᴴ)) ≤
      4 * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  have hF := Matrix.posSemidef_conjTranspose_mul_self F
  have hNonneg (M : Matrix B A ℂ) : 0 ≤ refMass (Fᴴ * F) M := by
    simpa only [refMass, Matrix.one_mul] using
      physicalCrossTerm_self_nonneg (1 : Matrix B B ℂ) (Fᴴ * F) Matrix.PosSemidef.one hF M
  obtain hK | hK := (hNonneg K).eq_or_lt
  · simp [refMass_zero_cross_left F X K L hK.symm, hK.symm, acceptedL1]
  obtain hL | hL := (hNonneg L).eq_or_lt
  · simp [refMass_zero_cross_right F X K L hL.symm, hL.symm, acceptedL1]
  let r : ℝ := (refMass (Fᴴ * F) L / refMass (Fᴴ * F) K) ^ (1 / 4 : ℝ)
  let M (k : Fin 4) := (2⁻¹ : ℂ) • ((r : ℂ) • K + zPhase k • ((r⁻¹ : ℝ) : ℂ) • L)
  have hPolar : K * (Fᴴ * X * F) * Lᴴ = ∑ k, zPhase k • (M k * (Fᴴ * X * F) * (M k)ᴴ) ∧
      (∑ k, refMass (Fᴴ * F) (M k)) = 2 * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) :=
    balanced_operator_polarization _ hF K L hK hL _
  rw [hPolar.1, map_sum]
  refine (cvqcPrivate9_acceptedL1_sum_le _).trans ?_
  simp only [map_smul, cvqcPrivate9_acceptedL1_smul, norm_zPhase, one_mul]
  calc
    _ ≤ ∑ k, 2 * η * refMass (Fᴴ * F) (M k) := Finset.sum_le_sum fun k _ => hPositive (M k)
    _ = _ := by rw [← Finset.mul_sum, hPolar.2]; ring

/-- The centered error of one preparation cross term follows from the positive-input
estimate for the affected copies. The continuation can include conditioning on public
records, averaging over hidden verifier keys, and discarding private records. -/
theorem acceptedPreparationCross_le {I A B O : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] [Fintype A] [Fintype B] [Fintype O]
    [DecidableEq A] [DecidableEq B] (S U : Finset I) (d : ℕ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hAgree : ∀ i, i ∉ S ∪ U → a i = b i) (F X : Matrix A A ℂ) (K L : Matrix B A ℂ)
    (target : O → ℂ)
    (T : Matrix (∀ i, R i) (∀ i, R i) ℂ →ₗ[ℂ] (Matrix B B ℂ →ₗ[ℂ] (O → ℂ)))
    (η : ℝ) (hη : 0 ≤ η)
    (hPositive : ∀ u : ∀ i, EuclideanSpace ℂ (R i),
      (∀ i, ‖u i‖ ≤ 1) → (∀ i, i ∉ S ∪ U → u i = a i) → ∀ M,
      acceptedL1 (centerAccepted target (T (copywiseOuterProduct u u) (M * (Fᴴ * X * F) * Mᴴ))) ≤
        2 * η * refMass (Fᴴ * F) M) :
    acceptedL1 (centerAccepted target (T (copywiseOuterProduct a b) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  let budget := 4 * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L)
  let P := copywisePolarizedVector (S ∪ U) a b
  obtain ⟨hPolar, hNorm⟩ := copywiseOuterProduct_polarization (S ∪ U) a b ha hb hAgree
  have hEach (zs : (S ∪ U : Finset I) → Fin 4) :
      acceptedL1 (centerAccepted target (T (copywiseOuterProduct (P zs) (P zs))
        (K * (Fᴴ * X * F) * Lᴴ))) ≤ budget :=
    cvqcPrivate9_acceptedL1_operatorCross_le F X K L
      ((centerAccepted target).comp (T (copywiseOuterProduct (P zs) (P zs)))) η
      (hPositive (P zs) (hNorm zs) (fun i hi => dif_neg hi))
  rw [hPolar, map_sum, LinearMap.sum_apply, map_sum]
  refine (cvqcPrivate9_acceptedL1_sum_le _).trans ?_
  simp only [map_smul, LinearMap.smul_apply, cvqcPrivate9_acceptedL1_smul]
  calc
    _ ≤ ∑ zs : (S ∪ U : Finset I) → Fin 4, ‖∏ i, zPhase (zs i)‖ * budget :=
      Finset.sum_le_sum fun zs _ => mul_le_mul_of_nonneg_left (hEach zs) (norm_nonneg _)
    _ ≤ (16 : ℝ) ^ d * budget := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (copywisePolarization_coefficient_bound S U d hS hU)
        (by unfold budget; positivity)
    _ = _ := by unfold budget; ring

/-- The secret average permits different local record alphabets on
different physical rosters. Only the actual polarized factors are used
in the positive estimate, preserving all their dependence on secrets. -/
theorem acceptedPreparationCross_dependentCopies_le {Θ I A B O : Type*} [Fintype I] [DecidableEq I]
    {R : Θ → I → Type*} [∀ θ i, Fintype (R θ i)] [Fintype A] [Fintype B] [Fintype O]
    [DecidableEq A] [DecidableEq B] (S U : Finset I) (d : ℕ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : ∀ θ : Θ, ∀ i, EuclideanSpace ℂ (R θ i)) (ha : ∀ θ i, ‖a θ i‖ ≤ 1) (hb : ∀ θ i, ‖b θ i‖ ≤ 1)
    (hAgree : ∀ θ i, i ∉ S ∪ U → a θ i = b θ i) (F X : Matrix A A ℂ) (K L : Matrix B A ℂ)
    (target : O → ℂ) (T : ((θ : Θ) → Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ) →ₗ[ℂ] (Matrix B B ℂ →ₗ[ℂ] (O → ℂ)))
    (η : ℝ) (hη : 0 ≤ η)
    (hPositive : ∀ (z : (S ∪ U : Finset I) → Fin 4) M,
      let u (θ : Θ) := copywisePolarizedVector (S ∪ U) (a θ) (b θ) z
      acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (u θ) (u θ)) (M * (Fᴴ * X * F) * Mᴴ))) ≤
        2 * η * refMass (Fᴴ * F) M) :
    acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (a θ) (b θ)) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  let budget := 4 * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L)
  let P (zs : (S ∪ U : Finset I) → Fin 4) (θ : Θ) := copywisePolarizedVector (S ∪ U) (a θ) (b θ) zs
  have hθ (θ : Θ) := copywiseOuterProduct_polarization (S ∪ U) (a θ) (b θ) (ha θ) (hb θ) (hAgree θ)
  have hPolar : (fun θ => copywiseOuterProduct (a θ) (b θ)) =
      ∑ zs : (S ∪ U : Finset I) → Fin 4, (∏ i, zPhase (zs i)) •
        (fun θ => copywiseOuterProduct (P zs θ) (P zs θ)) := by
    funext θ
    simpa only [Finset.sum_apply, Pi.smul_apply, P] using (hθ θ).1
  have hEach (zs : (S ∪ U : Finset I) → Fin 4) :
      acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (P zs θ) (P zs θ))
        (K * (Fᴴ * X * F) * Lᴴ))) ≤ budget :=
    cvqcPrivate9_acceptedL1_operatorCross_le F X K L
      ((centerAccepted target).comp (T (fun θ => copywiseOuterProduct (P zs θ) (P zs θ)))) η
      (hPositive zs)
  rw [hPolar, map_sum, LinearMap.sum_apply, map_sum]
  refine (cvqcPrivate9_acceptedL1_sum_le _).trans ?_
  simp only [map_smul, LinearMap.smul_apply, cvqcPrivate9_acceptedL1_smul]
  calc
    _ ≤ ∑ zs : (S ∪ U : Finset I) → Fin 4, ‖∏ i, zPhase (zs i)‖ * budget :=
      Finset.sum_le_sum fun zs _ => mul_le_mul_of_nonneg_left (hEach zs) (norm_nonneg _)
    _ ≤ (16 : ℝ) ^ d * budget := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (copywisePolarization_coefficient_bound S U d hS hU)
        (by unfold budget; positivity)
    _ = _ := by unfold budget; ring

/-- Polarize the secret-dependent copy states before averaging native
histories, using a single phase choice for each affected copy. Every local
state stays bounded separately at each secret, and the ciphertext operators
and their reference masses stay independent of that secret. -/
theorem acceptedPreparationCross_varyingSecrets_le {Θ I A B O : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] [Fintype A] [Fintype B] [Fintype O]
    [DecidableEq A] [DecidableEq B] (S U : Finset I) (d : ℕ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : Θ → ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ θ i, ‖a θ i‖ ≤ 1) (hb : ∀ θ i, ‖b θ i‖ ≤ 1)
    (hAgree : ∀ θ i, i ∉ S ∪ U → a θ i = b θ i) (F X : Matrix A A ℂ) (K L : Matrix B A ℂ)
    (target : O → ℂ) (T : (Θ → Matrix (∀ i, R i) (∀ i, R i) ℂ) →ₗ[ℂ] (Matrix B B ℂ →ₗ[ℂ] (O → ℂ)))
    (η : ℝ) (hη : 0 ≤ η)
    (hPositive : ∀ u : Θ → ∀ i, EuclideanSpace ℂ (R i),
      (∀ θ i, ‖u θ i‖ ≤ 1) → (∀ θ i, i ∉ S ∪ U → u θ i = a θ i) → ∀ M,
      acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (u θ) (u θ)) (M * (Fᴴ * X * F) * Mᴴ))) ≤
        2 * η * refMass (Fᴴ * F) M) :
    acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (a θ) (b θ)) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  refine acceptedPreparationCross_dependentCopies_le S U d hS hU a b ha hb hAgree F X K L target T η hη ?_
  intro zs
  apply hPositive
  · exact fun θ => (copywiseOuterProduct_polarization (S ∪ U) (a θ) (b θ) (ha θ) (hb θ) (hAgree θ)).2 zs
  · exact fun _ _ hi => dif_neg hi

private theorem cvqcPrivate9_sqrt_cross_sum_le {J : Type*} [Fintype J] (a b : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    (∑ j, Real.sqrt (a j * b j)) ≤ Real.sqrt (∑ j, a j) * Real.sqrt (∑ j, b j) := by
  simp_rw [Real.sqrt_mul (ha _)]
  exact Real.sum_sqrt_mul_sqrt_le _ ha hb

/-- Sum the centered error budgets of all cross terms, including both off-diagonal
indices and the common Kraus record, as in the Section 13 composition theorem. -/
theorem centeredPreparationExpansion_le {O S I J : Type*}
    [Fintype O] [Fintype S] [Fintype I] [Fintype J]
    (target : O → ℂ) (w : S → ℂ) (Y : S → I → I → J → O → ℂ)
    (mass : S → I → J → ℝ) (hMass : ∀ s i j, 0 ≤ mass s i j)
    (d : ℕ) (η W : ℝ) (hη : 0 ≤ η)
    (hCross : ∀ s i k j,
      acceptedL1 (centerAccepted target (Y s i k j)) ≤
        4 * 16 ^ d * η * Real.sqrt (mass s i j * mass s k j))
    (hW : (∑ s, ‖w s‖ * (∑ i, Real.sqrt (∑ j, mass s i j)) ^ 2) ≤ W) :
    acceptedL1 (centerAccepted target (∑ s, w s • ∑ i, ∑ k, ∑ j, Y s i k j)) ≤
      4 * 16 ^ d * W * η := by
  let budget : ℝ := 4 * 16 ^ d * η
  have hBudget : 0 ≤ budget := by unfold budget; positivity
  have hSector (s : S) :
      acceptedL1 (∑ i, ∑ k, ∑ j, centerAccepted target (Y s i k j)) ≤
        budget * (∑ i, Real.sqrt (∑ j, mass s i j)) ^ 2 := by
    calc
      _ ≤ ∑ i, ∑ k, ∑ j, acceptedL1 (centerAccepted target (Y s i k j)) := by
        refine (cvqcPrivate9_acceptedL1_sum_le _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (cvqcPrivate9_acceptedL1_sum_le _).trans (Finset.sum_le_sum fun k _ => cvqcPrivate9_acceptedL1_sum_le _)
      _ ≤ budget * (∑ i, Real.sqrt (∑ j, mass s i j)) ^ 2 := by
        let f (i : I) := Real.sqrt (∑ j, mass s i j)
        have hProduct : budget * (∑ i, f i) ^ 2 = ∑ i, ∑ k, budget * (f i * f k) := by
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
        change _ ≤ budget * (∑ i, f i) ^ 2
        rw [hProduct]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        calc
          _ ≤ ∑ j, budget * Real.sqrt (mass s i j * mass s k j) :=
            Finset.sum_le_sum fun j _ => hCross s i k j
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (cvqcPrivate9_sqrt_cross_sum_le _ _ (hMass s i) (hMass s k)) hBudget
  simp only [map_sum, map_smul]
  refine (cvqcPrivate9_acceptedL1_sum_le _).trans ?_
  simp only [cvqcPrivate9_acceptedL1_smul]
  calc
    _ ≤ ∑ s, ‖w s‖ * (budget * (∑ i, Real.sqrt (∑ j, mass s i j)) ^ 2) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hSector s) (norm_nonneg _)
    _ = budget * ∑ s, ‖w s‖ * (∑ i, Real.sqrt (∑ j, mass s i j)) ^ 2 := by
      simp only [Finset.mul_sum, mul_left_comm budget]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hW hBudget).trans_eq (by unfold budget; ring)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TagComposition


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder Kronecker

private theorem cvqcPrivate10_kronecker_le_of_nonneg {α β : Type*} [Fintype α] [Fintype β]
    {A B : Matrix α α ℂ} {C D : Matrix β β ℂ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hC : 0 ≤ C) (hCD : C ≤ D) :
    A ⊗ₖ C ≤ B ⊗ₖ D := by
  have hEq : B ⊗ₖ D - A ⊗ₖ C = (B - A) ⊗ₖ D + A ⊗ₖ (D - C) := by
    ext ⟨i, p⟩ ⟨j, q⟩
    simp only [Matrix.kronecker_apply, Matrix.sub_apply, Matrix.add_apply]
    ring
  apply Matrix.le_iff.mpr
  rw [hEq]
  exact ((Matrix.le_iff.mp hAB).kronecker (Matrix.nonneg_iff_posSemidef.mp (hC.trans hCD))).add
    ((Matrix.nonneg_iff_posSemidef.mp hA).kronecker (Matrix.le_iff.mp hCD))

/-- The orientation-dependent attenuation for one checked edge. -/
noncomputable def tagEdgeFactor (b c : Bool) : ℝ := if b = c then 1 else 24 / 25

/-- Computational basis for a list of disjoint checked tag pairs. -/
abbrev TagPairs : ℕ → Type
  | 0 => Unit
  | n + 1 => (Bool × Bool) × TagPairs n

instance (n : ℕ) : Fintype (TagPairs n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype ((Bool × Bool) × TagPairs n))

noncomputable def tagTensor : (n : ℕ) →
    (Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ) → Matrix (TagPairs n) (TagPairs n) ℂ
  | 0, _ => (1 : Matrix Unit Unit ℂ)
  | n + 1, R => R 0 ⊗ₖ tagTensor n fun i => R i.succ

/-- The physical computational-basis assignment to the disjoint pairs. -/
def tagPairsCoordinates : (n : ℕ) → TagPairs n ≃ (Fin n → Bool × Bool)
  | 0 => ⟨fun _ i => Fin.elim0 i, fun _ => (), fun _ => Subsingleton.elim _ _,
      fun _ => funext fun i => Fin.elim0 i⟩
  | n + 1 => ((Equiv.refl (Bool × Bool)).prodCongr (tagPairsCoordinates n)).trans
      (Fin.consEquiv (fun _ : Fin (n + 1) => Bool × Bool))

theorem tagTensor_apply (n : ℕ) (R : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (u v : TagPairs n) : tagTensor n R u v =
      ∏ i, R i (tagPairsCoordinates n u i) (tagPairsCoordinates n v i) := by
  induction n with
  | zero => simp [tagTensor]
  | succ n ih =>
    rw [tagTensor, Matrix.kronecker_apply, Fin.prod_univ_succ, ih]
    simp [tagPairsCoordinates]

/-- Averaging over all private label arrays is the tensor of the independent edge averages. -/
theorem tagTensor_sum_independent {A : Type*} [Fintype A] (n : ℕ)
    (T : Fin n → A → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (∑ a : Fin n → A, tagTensor n (fun i => T i (a i))) = tagTensor n (fun i => ∑ a, T i a) := by
  classical
  ext x y
  simp only [Matrix.sum_apply, tagTensor_apply, Fintype.prod_sum]

theorem tagTensor_nonneg (n : ℕ) (R : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hR : ∀ i, 0 ≤ R i) : 0 ≤ tagTensor n R := by

  induction n with
  | zero => exact (Matrix.PosSemidef.one (R := ℂ) (n := Unit)).nonneg
  | succ n ih =>
    exact ((Matrix.nonneg_iff_posSemidef.mp (hR 0)).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (ih (fun i => R i.succ) fun i => hR i.succ))).nonneg

private theorem cvqcPrivate10_tagTensor_le (n : ℕ) (R S : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hR : ∀ i, 0 ≤ R i) (hRS : ∀ i, R i ≤ S i) : tagTensor n R ≤ tagTensor n S := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact cvqcPrivate10_kronecker_le_of_nonneg (hR 0) (hRS 0)
      (tagTensor_nonneg n _ fun i => hR i.succ) (ih _ _ (fun i => hR i.succ) fun i => hRS i.succ)

private theorem cvqcPrivate10_tagTensor_smul (n : ℕ) (a : Fin n → ℝ)
    (R : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    tagTensor n (fun i => (a i : ℂ) • R i) = (∏ i, a i) • tagTensor n R := by
  induction n with
  | zero => rw [Fin.prod_univ_zero, one_smul, tagTensor, tagTensor]
  | succ n ih =>
    rw [tagTensor, tagTensor, ih, Fin.prod_univ_succ]
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, mul_assoc]

private noncomputable abbrev cvqcPrivate10_pairReference : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (1 / 4 : ℂ) • 1

/-- The averaged input across the checked edges with no selection on the private labels. -/
noncomputable def tagPairsReference (n : ℕ) : Matrix (TagPairs n) (TagPairs n) ℂ :=
  tagTensor n fun _ => cvqcPrivate10_pairReference

/-- The input averaged over the labels that pass for one fixed history's reports and
orientations. Each edge contributes its distinct pair of private tags. -/
noncomputable def tagPairsAccepted (n : ℕ) (b c reportX reportZ : Fin n → Bool)
    (F G : Matrix Bool Bool ℂ) : Matrix (TagPairs n) (TagPairs n) ℂ :=
  tagTensor n fun i => tagEdgeAverage (b i) (c i) (reportX i) (reportZ i) F G F G

/-- The one-edge bounds multiply across checked edges before any joint postprocessing. -/
theorem tagPairsAccepted_le (n : ℕ) (b c reportX reportZ : Fin n → Bool)
    (F G : Matrix Bool Bool ℂ) : tagPairsAccepted n b c reportX reportZ F G ≤
      (∏ i, tagEdgeFactor (b i) (c i)) • tagPairsReference n := by
  rw [tagPairsReference, ← cvqcPrivate10_tagTensor_smul]
  apply cvqcPrivate10_tagTensor_le
  · intro i
    exact tagEdgeAverage_nonneg _ _ _ _ _ _ _ _
  · intro i
    have h := tagEdgeAverage_le (b i) (c i) (reportX i) (reportZ i) F G F G
    by_cases hEq : b i = c i
    · simpa [tagEdgeFactor, hEq, cvqcPrivate10_pairReference] using h
    · simpa [tagEdgeFactor, hEq, cvqcPrivate10_pairReference, smul_smul, div_eq_mul_inv, mul_assoc] using h

/-- A positive linear test of the whole workspace preserves the product bound for the
selected history. The rest of the workspace may include previously retained quantum memory. -/
theorem tagPairs_history_bound {R : Type*} [Fintype R] (n : ℕ)
    (b c reportX reportZ : Fin n → Bool) (F G : Matrix Bool Bool ℂ)
    (ξ : Matrix R R ℂ) (hξ : 0 ≤ ξ)
    (test : Matrix (TagPairs n × R) (TagPairs n × R) ℂ →ₗ[ℝ] ℝ) (hTest : Monotone test) :
    test (tagPairsAccepted n b c reportX reportZ F G ⊗ₖ ξ) ≤
      (∏ i, tagEdgeFactor (b i) (c i)) * test (tagPairsReference n ⊗ₖ ξ) := by
  have hBound := cvqcPrivate10_kronecker_le_of_nonneg
    (tagTensor_nonneg n _ fun i => tagEdgeAverage_nonneg (b i) (c i) (reportX i) (reportZ i) F G F G)
    (tagPairsAccepted_le n b c reportX reportZ F G) hξ (le_refl ξ)
  simpa only [tagPairsAccepted, Matrix.smul_kronecker, map_smul, smul_eq_mul] using hTest hBound

/-- The attenuation is exactly a power of the number of disagreeing edges, counting each
distinct pair even if the underlying multigraph has parallel edges. -/
theorem tagEdgeFactor_prod (n : ℕ) (b c : Fin n → Bool) :
    (∏ i, tagEdgeFactor (b i) (c i)) =
      (24 / 25 : ℝ) ^ (Finset.univ.filter fun i => b i ≠ c i).card := by
  rw [← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : b i = c i <;> simp [tagEdgeFactor, h]

/-- The size of the smaller orientation class outside the designated bad sites. -/
def tagMinority {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (s : V → Bool) : ℕ :=
  min (Finset.univ.filter fun v => v ∉ S ∧ s v = false).card
    (Finset.univ.filter fun v => v ∉ S ∧ s v = true).card

/-- The history sum in the relative tag bound. Each fixed history can use its own
reports, orientation labels, and postprocessing map. The event and nonnegative weight
may depend on the full history. -/
theorem weighted_tag_relative_bound {V X : Type*} [Fintype V] [DecidableEq V]
    (G : Multigraph V) (S : Finset V) (α t : ℝ) (hα : 0 ≤ α)
    (hG : G.HasEdgeExpansion α) (hDegree : ∀ v, G.degree v ≤ 8)
    (histories : Finset X) (s : X → V → Bool) (w accepted total : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (htotal : ∀ x, 0 ≤ total x)
    (hHistory : ∀ x, accepted x ≤ (24 / 25 : ℝ) ^ G.disagreements S (s x) * total x) :
    (∑ x ∈ histories.filter (fun x => t ≤ tagMinority S (s x)), w x * accepted x) ≤
      (24 / 25 : ℝ) ^ (α * t - 8 * S.card) * ∑ x ∈ histories, w x * total x := by
  classical
  let H := histories.filter (fun x => t ≤ tagMinority S (s x))
  let c := (24 / 25 : ℝ) ^ (α * t - 8 * S.card)
  change (∑ x ∈ H, w x * accepted x) ≤ c * _
  have hPer (x : X) (hx : x ∈ H) : accepted x ≤ c * total x := by
    have ht : t ≤ tagMinority S (s x) := (Finset.mem_filter.mp hx).2
    have hExp : α * (tagMinority S (s x) : ℝ) - 8 * S.card ≤ G.disagreements S (s x) := by
      exact VerifiedMilestones.lemma_3_16 G 8 hDegree α hα hG S (s x)
    have hExponent : α * t - 8 * S.card ≤ G.disagreements S (s x) :=
      (sub_le_sub_right (mul_le_mul_of_nonneg_left ht hα) _).trans hExp
    have hPower := Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (24 / 25 : ℝ))
      (by norm_num : (24 / 25 : ℝ) ≤ 1) hExponent
    rw [Real.rpow_natCast] at hPower
    exact (hHistory x).trans (mul_le_mul_of_nonneg_right hPower (htotal x))
  calc
    _ ≤ ∑ x ∈ H, w x * (c * total x) :=
      Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hPer x hx) (hw x)
    _ = c * ∑ x ∈ H, w x * total x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
        mul_nonneg (hw x) (htotal x)

end QSampVerif

end


