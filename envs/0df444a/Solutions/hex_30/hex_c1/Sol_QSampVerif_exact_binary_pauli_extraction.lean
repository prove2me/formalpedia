-- Prove2me | solution 1 for QSampVerif.exact_binary_pauli_extraction
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-02T22:38:15.340155+00:00
-- url     : https://prove2.me/submissions/ab563a48-bc00-4d1c-b037-a066442dabc1

import Mathlib

set_option autoImplicit false

namespace QSampVerif.PauliBinary

private theorem exact_bit_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- The sign character of a binary inner product. -/
def sign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

@[simp] lemma sign_zero : sign 0 = 1 := by simp [sign]
@[simp] lemma sign_one : sign 1 = -1 := by simp [sign]

lemma sign_ne_zero (a : ZMod 2) : sign a ≠ 0 := by
  rcases exact_bit_cases a with rfl | rfl <;> simp

lemma sign_injective : Function.Injective sign := by
  intro a b h
  rcases exact_bit_cases a with rfl | rfl <;> rcases exact_bit_cases b with rfl | rfl <;> simp_all <;> norm_num at h

lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases exact_bit_cases a with rfl | rfl <;> rcases exact_bit_cases b with rfl | rfl <;> simp [h]


end QSampVerif.PauliBinary

namespace QSampVerif
open PauliBinary
open scoped Matrix
private abbrev PairingWord (n : ℕ) := Fin n → ZMod 2

theorem sum_sign_pairing {n : ℕ} (u : PairingWord n) :
    (∑ z : PairingWord n, sign (z ⬝ᵥ u)) = if u = 0 then (Fintype.card (PairingWord n) : ℂ) else 0 := by
  by_cases h : u = 0
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hi' : u i = 1 := by
      have hBit (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
      exact (hBit (u i)).resolve_left hi
    let unit : PairingWord n := Pi.single i 1
    have hSign (z : PairingWord n) : sign ((z + unit) ⬝ᵥ u) = -sign (z ⬝ᵥ u) := by
      rw [add_dotProduct, sign_add]
      simp [unit, single_dotProduct, hi']
    have hShift := Equiv.sum_comp (Equiv.addRight unit) (fun z : PairingWord n => sign (z ⬝ᵥ u))
    change (∑ z : PairingWord n, sign ((z + unit) ⬝ᵥ u)) = _ at hShift
    simp_rw [hSign, Finset.sum_neg_distrib] at hShift
    linear_combination -(1 / 2 : ℂ) * hShift


end QSampVerif

namespace QSampVerif

open PauliBinary
open scoped Matrix Kronecker

private abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- An exact representation of the binary X and Z observables on a Hilbert
space. The central commutator acts by the ordinary Pauli sign. -/
structure ExactPauliRepresentation (n : ℕ) (D : Type*) [Fintype D] [DecidableEq D] where
  X : Word n → Matrix D D ℂ
  Z : Word n → Matrix D D ℂ
  X_zero : X 0 = 1
  Z_zero : Z 0 = 1
  X_add : ∀ x y, X (x + y) = X x * X y
  Z_add : ∀ x y, Z (x + y) = Z x * Z y
  X_adjoint : ∀ x, (X x)ᴴ = X x
  Z_adjoint : ∀ z, (Z z)ᴴ = Z z
  Z_X : ∀ z x, Z z * X x = sign (z ⬝ᵥ x) • (X x * Z z)

namespace ExactPauliRepresentation

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

private theorem self_add {n : ℕ} (x : Word n) : x + x = 0 := by
  funext i
  exact CharTwo.add_eq_zero.mpr (rfl : x i = x i)

private theorem count_ne_zero : (Fintype.card (Word n) : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := Word n)).ne'

/-- Project onto the common plus eigenspace of the represented Z words. -/
noncomputable def zeroProjector (r : ExactPauliRepresentation n D) : Matrix D D ℂ :=
  (Fintype.card (Word n) : ℂ)⁻¹ • ∑ z, r.Z z

theorem zeroProjector_adjoint (r : ExactPauliRepresentation n D) :
    r.zeroProjectorᴴ = r.zeroProjector := by
  unfold zeroProjector
  simp only [Matrix.conjTranspose_smul, star_inv₀, star_natCast, Matrix.conjTranspose_sum, r.Z_adjoint]

theorem zeroProjector_mul_Z (r : ExactPauliRepresentation n D) (z : Word n) :
    r.zeroProjector * r.Z z = r.zeroProjector := by
  simp only [zeroProjector, Matrix.smul_mul, Matrix.sum_mul, ← r.Z_add]
  exact congrArg ((Fintype.card (Word n) : ℂ)⁻¹ • ·) (Equiv.sum_comp (Equiv.addRight z) r.Z)

theorem zeroProjector_square (r : ExactPauliRepresentation n D) :
    r.zeroProjector * r.zeroProjector = r.zeroProjector := by
  let M := r.zeroProjector
  change M * ((Fintype.card (Word n) : ℂ)⁻¹ • ∑ z, r.Z z) = M
  simp only [Matrix.mul_smul, Matrix.mul_sum, show ∀ z, M * r.Z z = M from r.zeroProjector_mul_Z,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [smul_smul, inv_mul_cancel₀ (count_ne_zero (n := n)), one_smul]

private theorem X_mul_Z_mul_X (r : ExactPauliRepresentation n D) (x z : Word n) :
    r.X x * r.Z z * r.X x = sign (z ⬝ᵥ x) • r.Z z := by
  rw [Matrix.mul_assoc, r.Z_X, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← r.X_add, self_add, r.X_zero, Matrix.one_mul]

private theorem Z_character (r : ExactPauliRepresentation n D) (z : Word n) :
    (∑ x : Word n, sign (z ⬝ᵥ x)) = if z = 0 then (Fintype.card (Word n) : ℂ) else 0 := by
  simpa only [dotProduct_comm] using sum_sign_pairing z

/-- Translating the zero eigenspace through all X words produces the full
identity. This identifies the correct normalization without a dimension guess. -/
theorem translatedZeroProjector_sum (r : ExactPauliRepresentation n D) :
    (∑ x, r.X x * r.zeroProjector * r.X x) = 1 := by
  simp only [zeroProjector, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    X_mul_Z_mul_X, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, Z_character r, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, r.Z_zero, smul_smul, inv_mul_cancel₀ (count_ne_zero (n := n)), one_smul]

/-- The exact extractor records which computational-basis label is brought
back to the zero eigenspace. The unmeasured degeneracy stays in the last factor. -/
noncomputable def extract (r : ExactPauliRepresentation n D) : Matrix (Word n × D) D ℂ :=
  Matrix.of fun i j => (r.zeroProjector * r.X i.1) i.2 j

theorem extract_isometry (r : ExactPauliRepresentation n D) :
    r.extractᴴ * r.extract = 1 := by
  have hGram : r.extractᴴ * r.extract =
      ∑ x : Word n, (r.zeroProjector * r.X x)ᴴ * (r.zeroProjector * r.X x) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, extract, Matrix.of_apply,
      Matrix.sum_apply, Fintype.sum_prod_type]
  rw [hGram]
  simp only [Matrix.conjTranspose_mul, r.X_adjoint, r.zeroProjector_adjoint, Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc r.zeroProjector, r.zeroProjector_square, ← Matrix.mul_assoc (r.X _)]
  exact r.translatedZeroProjector_sum

/-- X acts as a translation on the extracted computational register. -/
theorem extract_X (r : ExactPauliRepresentation n D) (x : Word n) (ψ : D → ℂ)
    (y : Word n) (j : D) :
    r.extract.mulVec ((r.X x).mulVec ψ) (y, j) = r.extract.mulVec ψ (y + x, j) := by
  have h (w : Word n) (v : D → ℂ) :
      r.extract.mulVec v (w, j) = (r.zeroProjector * r.X w).mulVec v j := rfl
  rw [h, h, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← r.X_add]

private theorem X_mul_Z (r : ExactPauliRepresentation n D) (x z : Word n) :
    r.X x * r.Z z = sign (z ⬝ᵥ x) • (r.Z z * r.X x) := by
  have hsign : sign (z ⬝ᵥ x) * sign (z ⬝ᵥ x) = 1 := by
    rw [← sign_add, CharTwo.add_eq_zero.mpr (rfl : z ⬝ᵥ x = z ⬝ᵥ x), sign_zero]
  rw [r.Z_X, smul_smul, hsign, one_smul]

/-- Z acts by the canonical binary character on the extracted register. -/
theorem extract_Z (r : ExactPauliRepresentation n D) (z : Word n) (ψ : D → ℂ)
    (y : Word n) (j : D) :
    r.extract.mulVec ((r.Z z).mulVec ψ) (y, j) =
      sign (z ⬝ᵥ y) * r.extract.mulVec ψ (y, j) := by
  have h (v : D → ℂ) :
      r.extract.mulVec v (y, j) = (r.zeroProjector * r.X y).mulVec v j := rfl
  rw [h, h, Matrix.mulVec_mulVec, Matrix.mul_assoc, r.X_mul_Z,
    Matrix.mul_smul, ← Matrix.mul_assoc, r.zeroProjector_mul_Z,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

end ExactPauliRepresentation

end QSampVerif

open QSampVerif
open scoped Matrix

theorem solution {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (X Z : (Fin n → ZMod 2) → Matrix D D ℂ)
    (hX0 : X 0 = 1) (hZ0 : Z 0 = 1)
    (hX : ∀ x y, X (x + y) = X x * X y)
    (hZ : ∀ x y, Z (x + y) = Z x * Z y)
    (hXa : ∀ x, (X x)ᴴ = X x) (hZa : ∀ x, (Z x)ᴴ = Z x)
    (hZX : ∀ z x, Z z * X x = (if z ⬝ᵥ x = 0 then (1 : ℂ) else -1) • (X x * Z z)) :
    ∃ V : Matrix ((Fin n → ZMod 2) × D) D ℂ,
      Vᴴ * V = 1 ∧
      (∀ x (ψ : D → ℂ) y j, V.mulVec ((X x).mulVec ψ) (y, j) = V.mulVec ψ (y + x, j)) ∧
      (∀ z (ψ : D → ℂ) y j, V.mulVec ((Z z).mulVec ψ) (y, j) =
        (if z ⬝ᵥ y = 0 then (1 : ℂ) else -1) * V.mulVec ψ (y, j)) := by
  let r : ExactPauliRepresentation n D := ⟨X, Z, hX0, hZ0, hX, hZ, hXa, hZa, hZX⟩
  exact ⟨r.extract, r.extract_isometry, r.extract_X, r.extract_Z⟩
