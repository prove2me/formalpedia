-- Prove2me | Definitions.hex_c7.hex_2a.Def_CVQC_Authentication_61dbfc4990
-- name    : CVQC_Authentication_61dbfc4990
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:20:22.962325+00:00
-- url     : https://prove2.me/theorems/c72ab938-35c6-5b66-af0d-d9aa363253de
-- title:
--   Canonical extended Pauli coordinates and tag encoding
-- statement:
--   - **Extended Pauli Canonical Chart.** The physical X axis acts on just its selected canonical coordinate, with both the sign-word and conjugation registers held fixed.
--   - **Extended Pauli Tag Codec.** The wire tracks list X, G and Z exponents in native index order.
--   - **Pauli Reference.** Pauli orthogonality gives the exact reduced reference norm for the four operator coefficients of an arbitrary rectangular one-qubit expansion.
--
--   The corresponding formal source files are [Lem_QSampVerif_ExtendedPauliCanonicalChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliCanonicalChart.lean), [Lem_QSampVerif_ExtendedPauliTagCodec](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliTagCodec.lean), [Lem_QSampVerif_PauliReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PauliReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliCanonicalChart.lean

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

import Definitions.hex_3d.hex_d5.Def_CVQC_Authentication_6aeb516a00
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ExtendedPauliCanonicalChart


set_option autoImplicit false
set_option maxRecDepth 2200

namespace QSampVerif.ExtendedPauli

open QAlgorithms PauliBinary
open scoped Matrix

private abbrev cvqcPrivate1_Word (k : ℕ) := Fin k → ZMod 2

variable {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
variable (ρ : ExtendedPauli k →* Matrix A A ℂ)
  (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central k 2) = -1)

private noncomputable abbrev cvqcPrivate1_E := signFlaggedExtract ρ hAdj hCentral

private theorem cvqcPrivate1_bitsOfZMod_single (i : Fin k) :
    bitsOfZMod (Pi.single i 1 : cvqcPrivate1_Word k) = axisMask i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [bitsOfZMod, axisMask]
  · simp [bitsOfZMod, axisMask, h]

private theorem cvqcPrivate1_binary_alternatives (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

private theorem cvqcPrivate1_localPauliX_entry (b : Bool) (y : ZMod 2) :
    sourceBranchEntry b pauliX (decide (y = 1)) (!(decide (y = 1))) = 1 := by
  rcases cvqcPrivate1_binary_alternatives y with h | h <;> subst y <;> cases b <;> simp [sourceBranchEntry, pauliX]

private theorem cvqcPrivate1_localPauliZ_entry (b : Bool) (y : ZMod 2) :
    sourceBranchEntry b pauliZ (decide (y = 1)) (decide (y = 1)) = sign y := by
  rcases cvqcPrivate1_binary_alternatives y with h | h <;> subst y <;> cases b <;>
    simp [sourceBranchEntry, pauliZ, PauliBinary.sign]

private theorem cvqcPrivate1_localPauliY_entry (b : Bool) (y : ZMod 2) :
    sourceBranchEntry b pauliY (decide (y = 1)) (!(decide (y = 1))) =
      branchPhase b * sign (y + 1) := by
  rcases cvqcPrivate1_binary_alternatives y with rfl | rfl
  · cases b <;> norm_num [sourceBranchEntry, pauliY, PauliBinary.sign, branchPhase]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide]
    cases b <;> norm_num [sourceBranchEntry, pauliY, PauliBinary.sign, branchPhase]

/-- The physical X axis acts on just its selected canonical coordinate,
with both the sign-word and conjugation registers held fixed. -/
theorem signFlaggedExtract_X_site (i : Fin k) (s y : cvqcPrivate1_Word k) (b : Bool) (j : A) (ψ : A → ℂ) :
    (cvqcPrivate1_E ρ hAdj hCentral).mulVec ((ρ (xWord (axisMask i))).mulVec ψ) (s, b, y, j) =
      sourceBranchEntry b pauliX (decide (y i = 1)) (!(decide (y i = 1))) *
        (cvqcPrivate1_E ρ hAdj hCentral).mulVec ψ (s, b, y + Pi.single i 1, j) := by
  rw [cvqcPrivate1_localPauliX_entry, one_mul, ← cvqcPrivate1_bitsOfZMod_single i]
  exact signFlaggedExtract_X ρ hAdj hCentral _ _ _ _ _ _

theorem signFlaggedExtract_Z_site (i : Fin k) (s y : cvqcPrivate1_Word k) (b : Bool) (j : A) (ψ : A → ℂ) :
    (cvqcPrivate1_E ρ hAdj hCentral).mulVec ((ρ (zWord (axisMask i))).mulVec ψ) (s, b, y, j) =
      sourceBranchEntry b pauliZ (decide (y i = 1)) (decide (y i = 1)) *
        (cvqcPrivate1_E ρ hAdj hCentral).mulVec ψ (s, b, y, j) := by
  rw [cvqcPrivate1_localPauliZ_entry, ← cvqcPrivate1_bitsOfZMod_single i, signFlaggedExtract_Z]
  simp [single_dotProduct]

theorem signFlaggedExtract_Y_site (i : Fin k) (s y : cvqcPrivate1_Word k) (b : Bool) (j : A) (ψ : A → ℂ) :
    (cvqcPrivate1_E ρ hAdj hCentral).mulVec
        ((ρ (central k 1 * (xWord (axisMask i) * zWord (axisMask i)))).mulVec ψ) (s, b, y, j) =
      sourceBranchEntry b pauliY (decide (y i = 1)) (!(decide (y i = 1))) *
        (cvqcPrivate1_E ρ hAdj hCentral).mulVec ψ (s, b, y + Pi.single i 1, j) := by
  rw [cvqcPrivate1_localPauliY_entry, map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h (z : cvqcPrivate1_Word k) : (Pi.single i 1 ⬝ᵥ z) = z i := by simp [single_dotProduct]
  simp only [cvqcPrivate1_E]
  rw [signFlaggedExtract_central, ← cvqcPrivate1_bitsOfZMod_single i, signFlaggedExtract_X, signFlaggedExtract_Z, h]
  simp [Pi.add_apply, mul_assoc]

theorem signFlaggedExtract_G_site (i : Fin k) (s y : cvqcPrivate1_Word k) (b : Bool) (j : A) (ψ : A → ℂ) :
    (cvqcPrivate1_E ρ hAdj hCentral).mulVec ((canonicalGWord ρ hAdj hCentral (axisMask i)).mulVec ψ) (s, b, y, j) =
      sourceBranchEntry b sourceAxisG (decide (y i = 1)) (!(decide (y i = 1))) *
        (cvqcPrivate1_E ρ hAdj hCentral).mulVec ψ (s, b, y + Pi.single i 1, j) := by
  let e : cvqcPrivate1_Word k := Pi.single i 1
  have hMask : bitsOfZMod e = axisMask i := cvqcPrivate1_bitsOfZMod_single i
  have hC : canonicalGCoefficient e y b =
      sourceBranchEntry b sourceAxisG (decide (y i = 1)) (!(decide (y i = 1))) := by
    rw [canonicalGCoefficient_eq_physical, Finset.prod_eq_single i]
    · simp [e, bitsOfZMod]
    · intro t _ hti
      simp [e, Pi.single_eq_of_ne hti]
    · simp
  rw [← hMask, ← hC]
  exact signFlaggedExtract_canonicalG ρ hAdj hCentral e s y b j ψ

theorem signFlaggedExtract_F_site (i : Fin k) (s y : cvqcPrivate1_Word k) (b : Bool) (j : A) (ψ : A → ℂ) :
    (cvqcPrivate1_E ρ hAdj hCentral).mulVec ((canonicalFWord ρ hAdj hCentral (axisMask i)).mulVec ψ) (s, b, y, j) =
      sourceBranchEntry b sourceAxisF (decide (y i = 1)) (!(decide (y i = 1))) *
        (cvqcPrivate1_E ρ hAdj hCentral).mulVec ψ (s, b, y + Pi.single i 1, j) := by
  let e : cvqcPrivate1_Word k := Pi.single i 1
  have hMask : bitsOfZMod e = axisMask i := cvqcPrivate1_bitsOfZMod_single i
  have hC : canonicalFCoefficient e y b =
      sourceBranchEntry b sourceAxisF (decide (y i = 1)) (!(decide (y i = 1))) := by
    rw [canonicalFCoefficient_eq_physical, Finset.prod_eq_single i]
    · simp [e, bitsOfZMod]
    · intro t _ hti
      simp [e, Pi.single_eq_of_ne hti]
    · simp
  rw [← hMask, ← hC]
  exact signFlaggedExtract_canonicalF ρ hAdj hCentral e s y b j ψ

end QSampVerif.ExtendedPauli

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ExtendedPauliTagCodec


set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms

/-- A central exponent is encoded low bit first. -/
def phaseTag : Qubits 2 ≃ ZMod 4 where
  toFun b := ((b 0).toNat + 2 * (b 1).toNat : ℕ)
  invFun p := ![p.val.testBit 0, p.val.testBit 1]
  left_inv := by decide
  right_inv := by decide

private def cvqcPrivate2_letterTracks (n : ℕ) :
    Qubits n × (Qubits n × Qubits n) ≃ (Fin n → ExtendedPauliLetter) where
  toFun x i := ⟨x.1 i, x.2.1 i, x.2.2 i⟩
  invFun w := (fun i => (w i).x, fun i => (w i).g, fun i => (w i).z)
  left_inv x := by rcases x with ⟨x, g, z⟩; rfl
  right_inv w := by
    funext i
    change (⟨(w i).x, (w i).g, (w i).z⟩ : ExtendedPauliLetter) = w i
    cases w i
    rfl

/-- The wire tracks list X, G and Z exponents in native index order. -/
def wordTag (n : ℕ) : Qubits (3 * n) ≃ (Fin n → ExtendedPauliLetter) :=
  (Equiv.cast (congrArg Qubits (by omega : 3 * n = n + (n + n)))).trans
    ((qubitsAppendEquiv n (n + n)).trans
      ((Equiv.prodCongr (Equiv.refl (Qubits n)) (qubitsAppendEquiv n n)).trans (cvqcPrivate2_letterTracks n)))

/-- The reversible normal-form chart of one extended-Pauli tag. -/
def normalTag (n : ℕ) : Qubits (2 + 3 * n) ≃ ExtendedPauli n :=
  (qubitsAppendEquiv 2 (3 * n)).trans
    ((Equiv.prodCongr phaseTag (wordTag n)).trans
      { toFun := fun p => ⟨p.1, p.2⟩
        invFun := fun g => (g.phase, g.word)
        left_inv := fun p => by cases p; rfl
        right_inv := fun g => by cases g; rfl })

/-- The order of the two group tags agrees with the regular isometry. -/
def normalTagPair (n : ℕ) : Qubits (2 * (2 + 3 * n)) ≃ ExtendedPauli n × ExtendedPauli n :=
  (Equiv.cast (congrArg Qubits (by omega : 2 * (2 + 3 * n) = (2 + 3 * n) + (2 + 3 * n)))).trans
    ((qubitsAppendEquiv (2 + 3 * n) (2 + 3 * n)).trans (Equiv.prodCongr (normalTag n) (normalTag n)))

theorem normalTag_phase {n : ℕ} (b : Qubits (2 + 3 * n)) :
    (normalTag n b).phase = phaseTag ((qubitsAppendEquiv 2 (3 * n) b).1) := rfl

theorem normalTag_word {n : ℕ} (b : Qubits (2 + 3 * n)) :
    (normalTag n b).word = wordTag n ((qubitsAppendEquiv 2 (3 * n) b).2) := rfl

theorem central_left_coords {n : ℕ} (p : ZMod 4) (g : ExtendedPauli n) :
    central n p * g = ⟨p + g.phase, g.word⟩ := by
  rw [central_commutes, central_mul_coords, add_comm]

theorem phaseTag_flip_high (b : Qubits 2) :
    phaseTag ![b 0, !(b 1)] = phaseTag b + 2 := by
  have h (x y : Bool) : phaseTag ![x, !y] = phaseTag ![x, y] + 2 := by decide +revert
  have hb : ![b 0, b 1] = b := by funext i; fin_cases i <;> rfl
  rw [← hb]
  exact h (b 0) (b 1)

theorem phaseTag_increment (b : Qubits 2) :
    phaseTag ![!(b 0), xor (b 1) (b 0)] = phaseTag b + 1 := by
  have h (x y : Bool) : phaseTag ![!x, xor y x] = phaseTag ![x, y] + 1 := by decide +revert
  have hb : ![b 0, b 1] = b := by funext i; fin_cases i <;> rfl
  rw [← hb]
  exact h (b 0) (b 1)

end QSampVerif.ExtendedPauli

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PauliReference


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Stabilizer
open scoped Matrix Kronecker ComplexConjugate

def pauliBasis (j : Fin 4) : Matrix Bool Bool ℂ :=
  (![Pauli.I, Pauli.X, Pauli.Y, Pauli.Z] j).mat

private theorem cvqcPrivate3_pauliBasis_trace_inner (i j : Fin 4) :
    ((pauliBasis i)ᴴ * pauliBasis j).trace = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliBasis, Pauli.mat, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool, Complex.I_mul_I]

private theorem cvqcPrivate3_traceExtracted_kronecker {Q R : Type*} [Fintype Q]
    (A : Matrix Q Q ℂ) (B : Matrix R R ℂ) :
    traceExtracted (A ⊗ₖ B) = A.trace • B := by
  ext i j
  simp [traceExtracted, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

private theorem cvqcPrivate3_traceExtracted_sum {Q R J : Type*} [Fintype Q] [Fintype J]
    (U : J → Matrix (Q × R) (Q × R) ℂ) :
    traceExtracted (∑ j, U j) = ∑ j, traceExtracted (U j) := by
  ext i j
  simp only [traceExtracted, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Pauli orthogonality gives the exact reduced reference norm for the four operator
coefficients of an arbitrary rectangular one-qubit expansion. -/
theorem pauli_partial_reference {R S : Type*} [Fintype R] [Fintype S]
    (B : Fin 4 → Matrix S R ℂ) :
    let M := ∑ j, pauliBasis j ⊗ₖ B j
    (∑ j, (B j)ᴴ * B j) = (1 / 2 : ℂ) • traceExtracted (Mᴴ * M) := by
  dsimp only
  simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, cvqcPrivate3_traceExtracted_sum, cvqcPrivate3_traceExtracted_kronecker, cvqcPrivate3_pauliBasis_trace_inner]
  have hCoef (i j : Fin 4) :
      (if i = j then (2 : ℂ) else 0) • ((B i)ᴴ * B j) =
        if i = j then (2 : ℂ) • ((B i)ᴴ * B i) else 0 := by
    split_ifs with h
    · rw [h]
    · simp
  simp only [hCoef, Fintype.sum_ite_eq']
  rw [← Finset.smul_sum, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

private theorem cvqcPrivate3_traceExtracted_mul_identity_right {Q R : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype R] (M : Matrix (Q × R) (Q × R) ℂ) (ρ : Matrix R R ℂ) :
    traceExtracted (M * ((1 : Matrix Q Q ℂ) ⊗ₖ ρ)) = traceExtracted M * ρ := by
  ext i j
  simp only [traceExtracted, Matrix.of_apply, Matrix.mul_apply]
  calc
    _ = ∑ q : Q, ∑ r : R, M (q, i) (q, r) * ρ r j := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hp
        simp [hp]
      · simp
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]

/-- Summing the four Pauli-coefficient weights equals the weight for the original
map after inserting a maximally mixed measured qubit. -/
theorem pauli_reference_trace {R S : Type*} [Fintype R] [Fintype S]
    (B : Fin 4 → Matrix S R ℂ) (ρ : Matrix R R ℂ) :
    let M := ∑ j, pauliBasis j ⊗ₖ B j
    ∑ j, (B j * ρ * (B j)ᴴ).trace =
      (M * (((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) ⊗ₖ ρ) * Mᴴ).trace := by
  let M := ∑ j, pauliBasis j ⊗ₖ B j
  change ∑ j, (B j * ρ * (B j)ᴴ).trace =
    (M * (((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) ⊗ₖ ρ) * Mᴴ).trace
  have hRotate (j : Fin 4) : (B j * ρ * (B j)ᴴ).trace = ((B j)ᴴ * B j * ρ).trace :=
    Matrix.trace_mul_cycle ..
  simp only [hRotate, ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [pauli_partial_reference B, Matrix.smul_kronecker, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  rw [← cvqcPrivate3_traceExtracted_mul_identity_right, traceExtracted_trace]
  exact (Matrix.trace_mul_cycle M ((1 : Matrix Bool Bool ℂ) ⊗ₖ ρ) Mᴴ).symm

/-- The transpose on a qubit is the four-term signed Pauli identity used in the
minority orientation correction. The identity holds for all complex matrices. -/
theorem transpose_eq_pauli_conjugations (A : Matrix Bool Bool ℂ) :
    Aᵀ = (1 / 2 : ℂ) • (A + pauliX * A * pauliX - pauliY * A * pauliY + pauliZ * A * pauliZ) := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, pauliX, pauliY, pauliZ, Matrix.diagonal] <;>
    ring_nf <;> simp [pow_two, Complex.I_mul_I] <;> ring

end QSampVerif

end


