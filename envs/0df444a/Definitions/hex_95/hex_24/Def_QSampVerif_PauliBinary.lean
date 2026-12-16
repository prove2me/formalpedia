-- Prove2me | Definitions.hex_95.hex_24.Def_QSampVerif_PauliBinary
-- name    : QSampVerif_PauliBinary
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T15:49:38.029341+00:00
-- url     : https://prove2.me/theorems/9524d2bc-9c2e-5cd9-b541-70da5defb8b3
-- title:
--   Binary coordinates and matrix action of Pauli strings
-- statement:
--   A Pauli string on $n$ qubits is represented by binary words $x,z\in\mathbf F_2^n$ and a nonzero phase. Its action on the computational basis translates by $x$ and multiplies by the character indexed by $z$. The API gives the matrix entries and unitary action, characterizes equality up to phase, and gives the commutation criterion in binary coordinates.
--
--   These coordinates are used for the CSS check space and authenticated syndrome computations in the verification protocol.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_PauliBinary.lean

/-
Source adapted from https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_PauliBinary.lean.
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

import Definitions.hex_80.hex_ea.Def_QSampVerif_cssGroup
/-!
# Binary representation of Pauli strings

The bit-flip word records the computational-basis translation. The phase-flip
word records the binary character, with the factors of `i` from `Y` included
in the overall phase. This representation gives the phase-free labels, the
Pauli weight, and the commutation condition used by CSS codes.
-/

set_option autoImplicit false

namespace QSampVerif.PauliBinary

open QAlgorithms QAlgorithms.Stabilizer
open scoped Matrix

private lemma bit_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- The binary coordinate contributing a bit flip. -/
def xBit : Pauli → ZMod 2
  | .I | .Z => 0
  | .X | .Y => 1

/-- The binary coordinate contributing a phase flip. -/
def zBit : Pauli → ZMod 2
  | .I | .X => 0
  | .Y | .Z => 1

/-- The bit-flip word of a Pauli string. -/
def xWord {n : ℕ} (P : PauliString n) : Fin n → ZMod 2 := xBit ∘ P.ops

/-- The phase-flip word of a Pauli string. -/
def zWord {n : ℕ} (P : PauliString n) : Fin n → ZMod 2 := zBit ∘ P.ops

/-- The sign character of a binary inner product. -/
def sign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

@[simp] lemma sign_zero : sign 0 = 1 := by simp [sign]
@[simp] lemma sign_one : sign 1 = -1 := by simp [sign]

lemma sign_ne_zero (a : ZMod 2) : sign a ≠ 0 := by
  rcases bit_cases a with rfl | rfl <;> simp

lemma sign_injective : Function.Injective sign := by
  intro a b h
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp_all <;> norm_num at h

lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp [h]

lemma sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, sign_add, ih]

private def yPhase : Pauli → ℂ
  | .Y => Complex.I
  | _ => 1

/-- The overall phase after moving every local `Y` factor into `XZ` form. -/
def scalar {n : ℕ} (P : PauliString n) : ℂ :=
  Complex.I ^ P.phase.val * ∏ i, yPhase (P.ops i)

lemma scalar_ne_zero {n : ℕ} (P : PauliString n) : scalar P ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (Finset.prod_ne_zero_iff.2 ?_)
  intro i _
  cases P.ops i <;> simp [yPhase, Complex.I_ne_zero]

private def bit (a : ZMod 2) : Bool := decide (a = 1)

private def unbit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The computational basis, with its indices written as binary vectors. -/
def bitsEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ Qubits n where
  toFun := bitsOfZMod
  invFun := fun x i => unbit (x i)
  left_inv := by
    intro x
    funext i
    change unbit (bit (x i)) = x i
    rcases bit_cases (x i) with h | h <;> simp [h, bit, unbit]
  right_inv := by
    intro x
    funext i
    change bit (unbit (x i)) = x i
    cases x i <;> simp [bit, unbit]

@[simp] lemma bitsEquiv_apply {n : ℕ} (x : Fin n → ZMod 2) : bitsEquiv n x = bitsOfZMod x := rfl

private lemma pauli_entry (p : Pauli) (y z : ZMod 2) :
    p.mat (bit y) (bit z) = if y = z + xBit p then yPhase p * sign (zBit p * z) else 0 := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases bit_cases y with rfl | rfl <;> rcases bit_cases z with rfl | rfl <;> cases p <;>
    simp [bit, Pauli.mat, pauliX, pauliY, pauliZ, xBit, zBit, yPhase, h]

/-- A Pauli string has one nonzero entry per computational-basis column. The row is
translated by its bit-flip word and the coefficient is its phase character. -/
lemma matrix_entry {n : ℕ} (P : PauliString n) (y z : Fin n → ZMod 2) :
    P.toMatrix (bitsOfZMod y) (bitsOfZMod z) =
      if y = z + xWord P then scalar P * sign (zWord P ⬝ᵥ z) else 0 := by
  have hEntry (i : Fin n) := pauli_entry (P.ops i) (y i) (z i)
  simp only [PauliString.toMatrix, Matrix.of_apply]
  change Complex.I ^ P.phase.val * ∏ i, (P.ops i).mat (bit (y i)) (bit (z i)) = _
  simp_rw [hEntry]
  by_cases h : y = z + xWord P
  · have hi (i : Fin n) : y i = z i + xBit (P.ops i) := congrFun h i
    simp only [if_pos h, if_pos (hi _), Finset.prod_mul_distrib, scalar, mul_assoc]
    rw [dotProduct, sign_sum]
    rfl
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hFactor : (if y i = z i + xBit (P.ops i) then
        yPhase (P.ops i) * sign (zBit (P.ops i) * z i) else 0) = 0 := if_neg hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hFactor, mul_zero, if_neg h]

/-- Phase multiples of a Pauli string have identical binary labels. -/
lemma words_eq_of_phase_multiple {n : ℕ} {P Q : PauliString n} {a : ℂ}
    (h : P.toMatrix = a • Q.toMatrix) : xWord P = xWord Q ∧ zWord P = zWord Q := by
  have entry (y z : Fin n → ZMod 2) := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ =>
    M (bitsOfZMod y) (bitsOfZMod z)) h
  simp only [Matrix.smul_apply, smul_eq_mul, matrix_entry] at entry
  have hx : xWord P = xWord Q := by
    have h0 := entry (xWord P) 0
    simp only [zero_add, dotProduct_zero, sign_zero, mul_one, if_true] at h0
    by_contra hne
    rw [if_neg hne, mul_zero] at h0
    exact scalar_ne_zero P h0
  have hc : scalar P = a * scalar Q := by
    simpa [hx] using entry (xWord P) 0
  refine ⟨hx, ?_⟩
  ext i
  let u : Fin n → ZMod 2 := Pi.single i 1
  have hu := entry (u + xWord P) u
  simp only [← hx, if_true, ← mul_assoc, ← hc] at hu
  have hz := sign_injective (mul_left_cancel₀ (scalar_ne_zero P) hu)
  simpa [u, dotProduct_single] using hz

/-- The two binary words determine all individual Pauli factors. -/
lemma ops_eq_of_words_eq {n : ℕ} {P Q : PauliString n}
    (hx : xWord P = xWord Q) (hz : zWord P = zWord Q) : P.ops = Q.ops := by
  funext i
  have hxi := congrFun hx i
  have hzi := congrFun hz i
  change xBit (P.ops i) = xBit (Q.ops i) at hxi
  change zBit (P.ops i) = zBit (Q.ops i) at hzi
  cases hp : P.ops i <;> cases hq : Q.ops i <;> simp_all [xBit, zBit]

/-- Equal binary labels are equivalent to equality up to a Pauli phase. -/
lemma words_eq_iff_pauli_phase {n : ℕ} (P Q : PauliString n) :
    (xWord P = xWord Q ∧ zWord P = zWord Q) ↔
      ∃ c : ZMod 4, P.toMatrix = Complex.I ^ c.val • Q.toMatrix := by
  constructor
  · rintro ⟨hx, hz⟩
    have hOps := ops_eq_of_words_eq hx hz
    let k := P.phase.val + 4 - Q.phase.val
    have hQ := Q.phase.val_lt
    have hPow : Complex.I ^ (k : ZMod 4).val * Complex.I ^ Q.phase.val =
        Complex.I ^ P.phase.val := by
      rw [ZMod.val_natCast, ← Complex.I_pow_eq_pow_mod, ← pow_add]
      have hk : k + Q.phase.val = P.phase.val + 4 := by dsimp [k]; omega
      rw [hk, pow_add, Complex.I_pow_four, mul_one]
    refine ⟨(k : ZMod 4), ?_⟩
    ext y z
    simp only [PauliString.toMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      hOps, ← mul_assoc, hPow]
  · rintro ⟨_, h⟩
    exact words_eq_of_phase_multiple h

/-- The Pauli weight counts the union of the supports of its two binary words. -/
lemma weight_eq_binary_support {n : ℕ} (P : PauliString n) :
    P.weight = (Finset.univ.filter fun i => xWord P i ≠ 0 ∨ zWord P i ≠ 0).card := by
  unfold PauliString.weight opsWeight
  apply congrArg Finset.card
  ext i
  rw [Finset.mem_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ i),
    and_iff_right (Finset.mem_univ i)]
  change P.ops i ≠ .I ↔ xBit (P.ops i) ≠ 0 ∨ zBit (P.ops i) ≠ 0
  cases P.ops i <;> simp [xBit, zBit]

private lemma word_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  ext i
  rcases bit_cases (x i) with hxi | hxi <;> simp [hxi, h]

private lemma translate_eq_iff {n : ℕ} (x y z : Fin n → ZMod 2) :
    y = z + x ↔ z = y + x := by
  constructor <;> intro h <;> rw [h, add_assoc, word_add_self, add_zero]

/-- The output amplitude at `y` comes from `y + xWord P`, multiplied by its phase. -/
lemma act_apply {n : ℕ} (P : PauliString n) (ψ : EuclideanSpace ℂ (Qubits n))
    (y : Fin n → ZMod 2) :
    (act P.toMatrix ψ).ofLp (bitsOfZMod y) =
      scalar P * sign (zWord P ⬝ᵥ (y + xWord P)) * ψ.ofLp (bitsOfZMod (y + xWord P)) := by
  change (∑ j : Qubits n, P.toMatrix (bitsOfZMod y) j * ψ.ofLp j) = _
  rw [Finset.sum_eq_single (bitsOfZMod (y + xWord P))]
  · rw [matrix_entry, if_pos ((translate_eq_iff _ _ _).2 rfl)]
  · intro j _ hj
    obtain ⟨z, rfl⟩ := (bitsEquiv n).surjective j
    simp only [bitsEquiv_apply] at hj ⊢
    have hz : z ≠ y + xWord P := fun h => hj (congrArg bitsOfZMod h)
    simp [matrix_entry, translate_eq_iff _ y z, hz]
  · simp

private lemma norm_sign (a : ZMod 2) : ‖sign a‖ = 1 := by
  rcases bit_cases a with rfl | rfl <;> simp

private lemma norm_scalar {n : ℕ} (P : PauliString n) : ‖scalar P‖ = 1 := by
  have h (i : Fin n) : ‖yPhase (P.ops i)‖ = 1 := by
    cases P.ops i <;> simp [yPhase, Complex.norm_I]
  simp [scalar, norm_pow, norm_prod, h, Complex.norm_I]

/-- Every Pauli string defines a unitary operator. -/
lemma matrix_mem_unitary {n : ℕ} (P : PauliString n) :
    P.toMatrix ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  obtain ⟨a, rfl⟩ := (bitsEquiv n).surjective a
  obtain ⟨b, rfl⟩ := (bitsEquiv n).surjective b
  simp only [bitsEquiv_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (bitsOfZMod (a + xWord P))]
  · by_cases h : a = b
    · subst b
      rw [matrix_entry, if_pos ((translate_eq_iff _ _ _).2 rfl), Matrix.one_apply, if_pos rfl]
      let c := scalar P * sign (zWord P ⬝ᵥ (a + xWord P))
      change c * starRingEnd ℂ c = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [c, norm_scalar, norm_sign]
    · have hn : b ≠ a + xWord P + xWord P := by
        rwa [add_assoc, word_add_self, add_zero, ne_comm]
      have hab : bitsOfZMod a ≠ bitsOfZMod b := fun he => h ((bitsEquiv n).injective he)
      simp [matrix_entry P b, hn, Matrix.one_apply, hab]
  · intro j _ hj
    obtain ⟨z, rfl⟩ := (bitsEquiv n).surjective j
    simp only [bitsEquiv_apply] at hj ⊢
    have hz : z ≠ a + xWord P := fun h => hj (congrArg bitsOfZMod h)
    simp [matrix_entry P a, translate_eq_iff _ a z, hz]
  · simp

/-- The unitary element represented by a Pauli string. -/
noncomputable def toUnitary {n : ℕ} (P : PauliString n) : Matrix.unitaryGroup (Qubits n) ℂ :=
  ⟨P.toMatrix, matrix_mem_unitary P⟩

@[simp] lemma coe_toUnitary {n : ℕ} (P : PauliString n) :
    ((toUnitary P : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ) =
      P.toMatrix := rfl

lemma toUnitary_mem_pauliGroup {n : ℕ} (P : PauliString n) : toUnitary P ∈ pauliGroup n :=
  Subgroup.subset_closure ⟨P, rfl⟩

/-- The product translates by the sum of the bit-flip words, with the phase character of
both phase words and the additional pairing of the first phase word with the second flip. -/
lemma mul_entry {n : ℕ} (P Q : PauliString n) (y z : Fin n → ZMod 2) :
    (P.toMatrix * Q.toMatrix) (bitsOfZMod y) (bitsOfZMod z) =
      if y = z + xWord Q + xWord P then
        (scalar P * scalar Q) * sign ((zWord P + zWord Q) ⬝ᵥ z + zWord P ⬝ᵥ xWord Q)
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitsOfZMod (z + xWord Q))]
  · rw [matrix_entry, matrix_entry, if_pos rfl]
    split_ifs
    · simp only [dotProduct_add, add_dotProduct, sign_add]
      ring
    · exact zero_mul _
  · intro j _ hj
    obtain ⟨u, rfl⟩ := (bitsEquiv n).surjective j
    simp only [bitsEquiv_apply] at hj ⊢
    have hu : u ≠ z + xWord Q := fun h => hj (congrArg bitsOfZMod h)
    simp [matrix_entry, hu]
  · simp

/-- Two Pauli strings commute exactly when their two cross pairings agree. -/
lemma commute_iff {n : ℕ} (P Q : PauliString n) :
    P.Commute Q ↔ zWord P ⬝ᵥ xWord Q = zWord Q ⬝ᵥ xWord P := by
  constructor
  · intro h
    have h0 := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ =>
      M (bitsOfZMod (xWord Q + xWord P)) (bitsOfZMod (0 : Fin n → ZMod 2))) h
    simp only [mul_entry, zero_add, dotProduct_zero, add_comm (xWord P) (xWord Q), if_true] at h0
    rw [mul_comm (scalar Q) (scalar P)] at h0
    exact sign_injective (mul_left_cancel₀ (mul_ne_zero (scalar_ne_zero P) (scalar_ne_zero Q)) h0)
  · intro h
    ext y z
    obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective y
    obtain ⟨z, rfl⟩ := (bitsEquiv n).surjective z
    simp only [bitsEquiv_apply, mul_entry]
    rw [h, add_comm (zWord P) (zWord Q), mul_comm (scalar P) (scalar Q),
      add_right_comm z (xWord Q) (xWord P)]

/-- The positive-sign string of X factors specified by a binary word. -/
def xString {n : ℕ} (u : Fin n → ZMod 2) : PauliString n := ⟨0, xOps u⟩

/-- The positive-sign string of Z factors specified by a binary word. -/
def zString {n : ℕ} (w : Fin n → ZMod 2) : PauliString n := ⟨0, zOps w⟩

@[simp] lemma xWord_xString {n : ℕ} (u : Fin n → ZMod 2) : xWord (xString u) = u := by
  funext i
  rcases bit_cases (u i) with h | h <;> simp [xWord, xString, xOps, xBit, h]

@[simp] lemma zWord_xString {n : ℕ} (u : Fin n → ZMod 2) : zWord (xString u) = 0 := by
  funext i
  by_cases h : u i = 1 <;> simp [zWord, xString, xOps, zBit, h]

@[simp] lemma xWord_zString {n : ℕ} (w : Fin n → ZMod 2) : xWord (zString w) = 0 := by
  funext i
  by_cases h : w i = 1 <;> simp [xWord, zString, zOps, xBit, h]

@[simp] lemma zWord_zString {n : ℕ} (w : Fin n → ZMod 2) : zWord (zString w) = w := by
  funext i
  rcases bit_cases (w i) with h | h <;> simp [zWord, zString, zOps, zBit, h]

@[simp] lemma scalar_xString {n : ℕ} (u : Fin n → ZMod 2) : scalar (xString u) = 1 := by
  have h (i : Fin n) : yPhase (xOps u i) = 1 := by
    by_cases hi : u i = 1 <;> simp [xOps, yPhase, hi]
  simp [scalar, xString, h]

@[simp] lemma scalar_zString {n : ℕ} (w : Fin n → ZMod 2) : scalar (zString w) = 1 := by
  have h (i : Fin n) : yPhase (zOps w i) = 1 := by
    by_cases hi : w i = 1 <;> simp [zOps, yPhase, hi]
  simp [scalar, zString, h]

lemma commute_xString_iff {n : ℕ} (P : PauliString n) (u : Fin n → ZMod 2) :
    P.Commute (xString u) ↔ zWord P ⬝ᵥ u = 0 := by
  rw [commute_iff]
  simp

lemma commute_zString_iff {n : ℕ} (P : PauliString n) (w : Fin n → ZMod 2) :
    P.Commute (zString w) ↔ w ⬝ᵥ xWord P = 0 := by
  rw [commute_iff]
  simp [eq_comm]

end QSampVerif.PauliBinary


