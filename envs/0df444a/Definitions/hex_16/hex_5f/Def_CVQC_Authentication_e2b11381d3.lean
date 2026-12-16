-- Prove2me | Definitions.hex_16.hex_5f.Def_CVQC_Authentication_e2b11381d3
-- name    : CVQC_Authentication_e2b11381d3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T18:41:41.509545+00:00
-- url     : https://prove2.me/theorems/165f488e-e40a-50ab-805c-8ebd420af984
-- title:
--   Character projectors for extended Pauli coordinate signs
-- statement:
--   - **Extended Pauli Sign Flag.** The joint orthogonal projector onto one character of the commuting coordinate signs. The mask selects the signs and the label names the character.
--
--   The corresponding formal source files are [Lem_QSampVerif_ExtendedPauliSignFlag](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliSignFlag.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliSignFlag.lean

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

import Definitions.hex_9e.hex_3e.Def_CVQC_Authentication_38f8c303ce



set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms PauliBinary
open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
variable (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)

private theorem bitsOfZMod_xor (a b : Word n) :
    bitsOfZMod (a + b) = fun i => xor (bitsOfZMod a i) (bitsOfZMod b i) := by
  funext i
  have h (x y : ZMod 2) : decide (x + y = 1) = xor (decide (x = 1)) (decide (y = 1)) := by decide +revert
  exact h (a i) (b i)

private noncomputable abbrev ZModSignWord (a : Word n) := axisSignWord ρ hAdj hCentral (bitsOfZMod a)

private theorem ZModSignWord_add (a b : Word n) :
    ZModSignWord ρ hAdj hCentral a * ZModSignWord ρ hAdj hCentral b = ZModSignWord ρ hAdj hCentral (a + b) := by
  simp only [ZModSignWord, axisSignWord_mul, bitsOfZMod_xor]

private theorem ZModSignWord_zero : ZModSignWord ρ hAdj hCentral 0 = 1 := by
  exact axisSignWord_one ρ hAdj hCentral

private theorem signOrder_ne_zero : (Fintype.card (Word n) : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := Word n)).ne'

private theorem word_sum_zero_iff (a b : Word n) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    funext i
    exact CharTwo.add_eq_zero.mp (congrFun h i)
  · intro h
    subst b
    funext i
    exact CharTwo.add_eq_zero.mpr rfl

/-- The joint orthogonal projector onto one character of the commuting
coordinate signs. The mask selects the signs and the label names the character. -/
noncomputable def axisSignSpace (k : Word n) : Matrix D D ℂ :=
  (Fintype.card (Word n) : ℂ)⁻¹ • ∑ a : Word n, sign (a ⬝ᵥ k) • ZModSignWord ρ hAdj hCentral a

theorem axisSignSpace_adjoint (k : Word n) :
    (axisSignSpace ρ hAdj hCentral k)ᴴ = axisSignSpace ρ hAdj hCentral k := by
  have h (s : ZMod 2) : star (sign s) = sign s := by by_cases hs : s = 0 <;> simp [sign, hs]
  simp only [axisSignSpace, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_inv₀, star_natCast,
    h, axisSignWord_adjoint]

theorem axisSignSpace_mul_signWord (k a : Word n) :
    axisSignSpace ρ hAdj hCentral k * ZModSignWord ρ hAdj hCentral a =
      sign (a ⬝ᵥ k) • axisSignSpace ρ hAdj hCentral k := by
  let H := ZModSignWord ρ hAdj hCentral
  let c := fun z : Word n => sign (z ⬝ᵥ k)
  let m := (Fintype.card (Word n) : ℂ)⁻¹
  change (m • ∑ z, c z • H z) * H a = c a • (m • ∑ z, c z • H z)
  have hAdd (z : Word n) : H z * H a = H (z + a) := ZModSignWord_add ρ hAdj hCentral z a
  simp only [Matrix.smul_mul, Matrix.sum_mul, hAdd]
  have hs (z : Word n) : c z = c a * c (z + a) := by
    dsimp only [c]
    rw [add_dotProduct, ← sign_add, ← add_assoc, add_comm (a ⬝ᵥ k), add_assoc,
      CharTwo.add_eq_zero.mpr (rfl : a ⬝ᵥ k = a ⬝ᵥ k), add_zero]
  have hc : (∑ z, c z • H (z + a)) = c a • ∑ z, c z • H z := by
    calc
      _ = ∑ z, c a • (c (z + a) • H (z + a)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [smul_smul, ← hs z]
      _ = _ := by
        rw [← Finset.smul_sum]
        exact congrArg (c a • ·) (Equiv.sum_comp (Equiv.addRight a) (fun z => c z • H z))
  rw [hc, smul_comm m (c a)]

theorem axisSignSpace_mul (j k : Word n) :
    axisSignSpace ρ hAdj hCentral j * axisSignSpace ρ hAdj hCentral k =
      if j = k then axisSignSpace ρ hAdj hCentral j else 0 := by
  let P := axisSignSpace ρ hAdj hCentral j
  let M := (Fintype.card (Word n) : ℂ)⁻¹
  change P * (M • ∑ a : Word n, sign (a ⬝ᵥ k) • ZModSignWord ρ hAdj hCentral a) = _
  simp only [Matrix.mul_smul, Matrix.mul_sum, show ∀ a, P * ZModSignWord ρ hAdj hCentral a =
    sign (a ⬝ᵥ j) • P from axisSignSpace_mul_signWord ρ hAdj hCentral j, smul_smul, ← Finset.sum_smul]
  rw [← smul_smul]
  have hSum :
      (∑ a : Word n, sign (a ⬝ᵥ k) * sign (a ⬝ᵥ j)) =
        if j = k then (Fintype.card (Word n) : ℂ) else 0 := by
    simp only [← sign_add, ← dotProduct_add, sum_sign_pairing, word_sum_zero_iff, eq_comm (a := k) (b := j)]
  rw [hSum]
  split
  · change M • ((Fintype.card (Word n) : ℂ) • P) = P
    rw [smul_smul, show M * (Fintype.card (Word n) : ℂ) = 1 from inv_mul_cancel₀ signOrder_ne_zero, one_smul]
  · simp

theorem axisSignSpace_sum : (∑ k : Word n, axisSignSpace ρ hAdj hCentral k) = 1 := by
  have hChar (a : Word n) : (∑ k : Word n, sign (a ⬝ᵥ k)) =
      if a = 0 then (Fintype.card (Word n) : ℂ) else 0 := by
    simp_rw [dotProduct_comm a]
    exact sum_sign_pairing a
  simp only [axisSignSpace, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hChar, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ZModSignWord_zero, smul_smul,
    inv_mul_cancel₀ signOrder_ne_zero, one_smul]

theorem axisSignSpace_commutes_rep (k : Word n) (g : ExtendedPauli n) :
    Commute (axisSignSpace ρ hAdj hCentral k) (ρ g) := by
  show axisSignSpace ρ hAdj hCentral k * ρ g = ρ g * axisSignSpace ρ hAdj hCentral k
  simp only [axisSignSpace, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
    show ∀ a : Word n, ZModSignWord ρ hAdj hCentral a * ρ g = ρ g * ZModSignWord ρ hAdj hCentral a
      from fun a => (axisSignWord_commutes_rep ρ hAdj hCentral (bitsOfZMod a) g).eq]

/-- The exact extractor with the sign-word character in an extra classical
basis register, preserving the original conjugation phase flag. -/
noncomputable def signFlaggedExtract : Matrix (Word n × (Bool × (Word n × D))) D ℂ :=
  Matrix.of fun p i => (flaggedExtract ρ hAdj hCentral * axisSignSpace ρ hAdj hCentral p.1) p.2 i

theorem signFlaggedExtract_isometry :
    (signFlaggedExtract ρ hAdj hCentral)ᴴ * signFlaggedExtract ρ hAdj hCentral = 1 := by
  let V := flaggedExtract ρ hAdj hCentral
  let P := axisSignSpace ρ hAdj hCentral
  have hGram :
      (signFlaggedExtract ρ hAdj hCentral)ᴴ * signFlaggedExtract ρ hAdj hCentral = ∑ k, (V * P k)ᴴ * (V * P k) := by
    ext i j
    simp only [signFlaggedExtract, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply,
      Fintype.sum_prod_type, V, P]
  have hBlock (k : Word n) : (V * P k)ᴴ * (V * P k) = P k := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, P, axisSignSpace_adjoint]
    rw [← Matrix.mul_assoc Vᴴ V, flaggedExtract_isometry, Matrix.one_mul, axisSignSpace_mul, if_pos rfl]
  rw [hGram]
  simp only [hBlock, P, axisSignSpace_sum]

theorem signFlaggedExtract_sign (a k : Word n) (u : Bool × (Word n × D)) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec
      ((axisSignWord ρ hAdj hCentral (bitsOfZMod a)).mulVec ψ) (k, u) =
        sign (a ⬝ᵥ k) * (signFlaggedExtract ρ hAdj hCentral).mulVec ψ (k, u) := by
  let V := flaggedExtract ρ hAdj hCentral
  let P := axisSignSpace ρ hAdj hCentral k
  let H := ZModSignWord ρ hAdj hCentral a
  change (V * P).mulVec (H.mulVec ψ) u = sign (a ⬝ᵥ k) * (V * P).mulVec ψ u
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, axisSignSpace_mul_signWord, Matrix.mul_smul, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul]

theorem signFlaggedExtract_G_sign (a k : Word n) (u : Bool × (Word n × D)) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec ((ρ (gWord (bitsOfZMod a))).mulVec ψ) (k, u) =
      sign (a ⬝ᵥ k) *
        (signFlaggedExtract ρ hAdj hCentral).mulVec ((canonicalGWord ρ hAdj hCentral (bitsOfZMod a)).mulVec ψ) (k, u) := by
  rw [gWord_factorization ρ hAdj hCentral,
    ← (axisSignWord_commutes_canonicalGWord ρ hAdj hCentral (bitsOfZMod a) (bitsOfZMod a)).eq,
    ← Matrix.mulVec_mulVec, signFlaggedExtract_sign]

theorem signFlaggedExtract_F_sign (a k : Word n) (u : Bool × (Word n × D)) (ψ : D → ℂ) :
    (signFlaggedExtract ρ hAdj hCentral).mulVec
      ((ρ (central n (hammingWeight (bitsOfZMod a)) * gWord (bitsOfZMod a) * zWord (bitsOfZMod a))).mulVec ψ) (k, u) =
      sign (a ⬝ᵥ k) *
        (signFlaggedExtract ρ hAdj hCentral).mulVec ((canonicalFWord ρ hAdj hCentral (bitsOfZMod a)).mulVec ψ) (k, u) := by
  rw [fWord_factorization ρ hAdj hCentral,
    ← (axisSignWord_commutes_canonicalFWord ρ hAdj hCentral (bitsOfZMod a) (bitsOfZMod a)).eq,
    ← Matrix.mulVec_mulVec, signFlaggedExtract_sign]

end QSampVerif.ExtendedPauli


