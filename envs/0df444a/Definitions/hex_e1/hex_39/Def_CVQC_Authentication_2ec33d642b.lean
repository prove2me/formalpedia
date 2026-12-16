-- Prove2me | Definitions.hex_e1.hex_39.Def_CVQC_Authentication_2ec33d642b
-- name    : CVQC_Authentication_2ec33d642b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T17:40:31.957063+00:00
-- url     : https://prove2.me/theorems/e139c748-a12f-5201-adb7-0576cf071bf4
-- title:
--   Trap-code measurements and exact Pauli extraction
-- statement:
--   - **Trap Code X Measurement.** Basis changes apply a product of one-qubit Hadamards, expressed as the binary Fourier sum.
--   - **Trap Code Report Aggregation.** The unnormalized branch after measuring a report and retaining only its decoded label.
--   - **Exact Pauli Extraction.** An exact representation of the binary X and Z observables on a Hilbert space. The central commutator acts by the ordinary Pauli sign.
--   - **Extended Pauli Extraction.** On a sector where the central square acts as minus identity, the actual extended Pauli group representation has the exact X/Z extraction relations.
--
--   The corresponding formal source files are [Lem_QSampVerif_TrapCodeXMeasurement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapCodeXMeasurement.lean), [Lem_QSampVerif_TrapCodeReportAggregation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapCodeReportAggregation.lean), [Lem_QSampVerif_ExactPauliExtraction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExactPauliExtraction.lean), [Lem_QSampVerif_ExtendedPauliExtraction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliExtraction.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapCodeXMeasurement.lean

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

import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TrapCodeXMeasurement


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

private theorem cvqcPrivate1_double_zero (x : ZMod 2) : x + x = 0 := by decide +revert

private theorem cvqcPrivate1_word_add_self {ι : Type*} (x : BinaryWord ι) : x + x = 0 :=
  funext fun i => cvqcPrivate1_double_zero (x i)

/-- Basis changes apply a product of one-qubit Hadamards, expressed as the binary Fourier sum. -/
noncomputable def fourier {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : BinaryWord ι → Ref → ℂ) (k : BinaryWord ι) (r : Ref) : ℂ :=
  plusTrapScale ι * ∑ w, sign (k ⬝ᵥ w) * ψ w r

def unpadEquiv {ι : Type*} (π : Equiv.Perm ι) (x : BinaryWord ι) :
    BinaryWord ι ≃ BinaryWord ι where
  toFun w := (w + x) ∘ π
  invFun v := v ∘ π.symm + x
  left_inv w := by
    have hComp : ((w + x) ∘ π) ∘ π.symm = w + x := by
      funext i
      simp
    change (((w + x) ∘ π) ∘ π.symm) + x = w
    rw [hComp, add_assoc, cvqcPrivate1_word_add_self, add_zero]
  right_inv v := by
    change ((v ∘ π.symm + x) + x) ∘ π = v
    rw [add_assoc, cvqcPrivate1_word_add_self, add_zero]
    funext i
    simp

private theorem cvqcPrivate1_dotProduct_permute {ι : Type*} [Fintype ι] (π : Equiv.Perm ι)
    (a b : BinaryWord ι) : (a ∘ π) ⬝ᵥ (b ∘ π) = a ⬝ᵥ b :=
  Equiv.sum_comp π (fun i => a i * b i)

/-- A raw X-basis report is decoded by removing the Z mask and undoing the wire permutation. -/
def rawXIndex {ι : Type*} (π : Equiv.Perm ι) (p : Pad ι) (a : BinaryWord ι) : BinaryWord ι :=
  (a + p.z) ∘ π

/-- The Fourier amplitude of a padded ciphertext is the unpadded X report amplitude times the
global sign from the ciphertext X mask. The formula preserves arbitrary reference amplitudes. -/
theorem fourier_encrypt {ι Ref : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι)
    (p : Pad ι) (ψ : BinaryWord ι → Ref → ℂ) (a : BinaryWord ι) (r : Ref) :
    fourier (encrypt π p ψ) a r =
      sign (a ⬝ᵥ p.x) * fourier ψ (rawXIndex π p a) r := by
  unfold fourier
  rw [mul_left_comm (sign (a ⬝ᵥ p.x))]
  apply congrArg (plusTrapScale ι * ·)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (unpadEquiv π p.x) _ _ ?_
  intro w
  change sign (a ⬝ᵥ w) * (sign (p.z ⬝ᵥ (w + p.x)) * ψ ((w + p.x) ∘ π) r) =
    sign (a ⬝ᵥ p.x) * (sign (((a + p.z) ∘ π) ⬝ᵥ ((w + p.x) ∘ π)) * ψ ((w + p.x) ∘ π) r)
  rw [cvqcPrivate1_dotProduct_permute, ← mul_assoc, ← mul_assoc, ← sign_add, ← sign_add]
  congr 2
  calc
    _ = a ⬝ᵥ w + p.z ⬝ᵥ (w + p.x) + ((a ⬝ᵥ p.x) + (a ⬝ᵥ p.x)) := by
      rw [cvqcPrivate1_double_zero, add_zero]
    _ = _ := by simp only [add_dotProduct, dotProduct_add]; abel


noncomputable local instance {n : ℕ} (C : Submodule (ZMod 2) (BinaryWord (Fin n))) :
    Fintype C := Fintype.ofFinite _

/-- Summing a binary character over a code gives zero off its orthogonal space. -/
theorem character_sum {n : ℕ} (C : Submodule (ZMod 2) (BinaryWord (Fin n)))
    (x : BinaryWord (Fin n)) :
    (∑ c : C, sign ((c : BinaryWord (Fin n)) ⬝ᵥ x)) =
      if x ∈ binDual C then (Fintype.card C : ℂ) else 0 := by
  classical
  by_cases hx : x ∈ binDual C
  · rw [if_pos hx]
    have hTerm (c : C) : sign ((c : BinaryWord (Fin n)) ⬝ᵥ x) = 1 := by
      have hc : ∀ w ∈ C, w ⬝ᵥ x = 0 := hx
      rw [hc c c.property, sign_zero]
    simp only [hTerm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_univ]
  · rw [if_neg hx]
    change ¬ ∀ w ∈ C, w ⬝ᵥ x = 0 at hx
    push Not at hx
    obtain ⟨u, hu, hDot⟩ := hx
    have hBit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    have hOne : u ⬝ᵥ x = 1 := (hBit _).resolve_left hDot
    let e : C ≃ C := Equiv.addRight ⟨u, hu⟩
    let f (c : C) := sign ((c : BinaryWord (Fin n)) ⬝ᵥ x)
    have hNeg (c : C) : f (e c) = -f c := by
      change sign (((c : BinaryWord (Fin n)) + u) ⬝ᵥ x) = - _
      rw [add_dotProduct, sign_add, hOne, sign_one, mul_neg_one]
    have hSum := Equiv.sum_comp e f
    simp only [hNeg, Finset.sum_neg_distrib] at hSum
    change (∑ c, f c) = 0
    have hTwo : (2 : ℂ) * (∑ c, f c) = 0 := by
      rw [two_mul]
      nth_rw 2 [← hSum]
      simp
    exact (mul_eq_zero.mp hTwo).resolve_left (by norm_num)

private def cvqcPrivate1_logicalRepresentative (v : ℕ) (b : Bool) : BinaryWord (Fin (7 ^ v)) :=
  fun _ => if b then 1 else 0

private theorem cvqcPrivate1_logicalRepresentative_dual (v : ℕ) (b : Bool) :
    cvqcPrivate1_logicalRepresentative v b ∈ binDual (Steane.checks v) := by
  cases b
  · exact (binDual _).zero_mem
  · exact (Steane.allOnes_is_logical v).1

private theorem cvqcPrivate1_logicalRepresentative_sum (v : ℕ) (b : Bool) :
    (∑ i, cvqcPrivate1_logicalRepresentative v b i) = if b then 1 else 0 := by
  cases b <;> simp [cvqcPrivate1_logicalRepresentative, Nat.cast_pow, show (7 : ZMod 2) = 1 by decide]

private theorem cvqcPrivate1_coset_iff (v : ℕ) (b : Bool) (x : BinaryWord (Fin (7 ^ v))) :
    x + cvqcPrivate1_logicalRepresentative v b ∈ Steane.checks v ↔
      x ∈ binDual (Steane.checks v) ∧ CSS.logicalParity x = b := by
  rw [Steane.mem_checks_iff, (binDual (Steane.checks v)).add_mem_iff_left
    (cvqcPrivate1_logicalRepresentative_dual v b)]
  apply and_congr_right
  intro _
  simp only [Pi.add_apply, Finset.sum_add_distrib, cvqcPrivate1_logicalRepresentative_sum]
  change (∑ i, x i) + (if b then 1 else 0) = 0 ↔ decide ((∑ i, x i) = 1) = b
  have hCases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hCases (∑ i, x i) with h | h <;> cases b <;>
    simp [h, show (1 + 1 : ZMod 2) = 0 by decide]

/-- The unpadded X-basis amplitude of an encoded logical basis state. -/
theorem fourier_logicalState (v : ℕ) (b : Bool) (x : BinaryWord (Fin (7 ^ v))) :
    fourier (fun y (_ : Unit) => (CSS.logicalState v b).ofLp (bitsOfZMod y)) x () =
      if x ∈ binDual (Steane.checks v) then
        plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v *
          (Fintype.card (Steane.checks v) : ℂ) * sign (x ⬝ᵥ cvqcPrivate1_logicalRepresentative v b) else 0 := by
  classical
  let C := Steane.checks v
  let u := cvqcPrivate1_logicalRepresentative v b
  have hBasis :
      (∑ y : BinaryWord (Fin (7 ^ v)), sign (x ⬝ᵥ y) * (CSS.logicalState v b).ofLp (bitsOfZMod y)) =
        ∑ c : C, sign (x ⬝ᵥ (u + c)) * CSS.logicalNormalization v := by
    simp only [CSS.logicalState_amplitude, ← cvqcPrivate1_coset_iff, mul_ite, mul_zero, ← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun (c : C) _ => u + c.1)
    · intro c _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (u + ↑c) + u ∈ C
      have hSum : (u + (c : BinaryWord (Fin (7 ^ v)))) + u = c := by
        rw [add_right_comm, cvqcPrivate1_word_add_self, zero_add]
      rw [hSum]
      exact c.property
    · intro c hC d hD h
      exact Subtype.ext (add_left_cancel h)
    · intro y hy
      have hC : y + u ∈ C := (Finset.mem_filter.mp hy).2
      refine ⟨⟨y + u, hC⟩, Finset.mem_univ _, ?_⟩
      change u + (y + u) = y
      rw [add_comm y u, ← add_assoc, cvqcPrivate1_word_add_self, zero_add]
    · intro c _
      rfl
  unfold fourier
  rw [hBasis]
  simp only [dotProduct_add, sign_add, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hComm (c : C) : x ⬝ᵥ (c : BinaryWord (Fin (7 ^ v))) = (c : BinaryWord (Fin (7 ^ v))) ⬝ᵥ x :=
    dotProduct_comm _ _
  simp only [hComm]
  rw [character_sum]
  dsimp only [C,u]
  by_cases hx : x ∈ binDual (Steane.checks v)
  · rw [if_pos hx, if_pos hx]
    ring
  · simp only [if_neg hx, mul_zero, zero_mul]


private theorem cvqcPrivate1_logicalRepresentative_sign (v : ℕ) (x : BinaryWord (Fin (7 ^ v))) (b : Bool) :
    sign (x ⬝ᵥ cvqcPrivate1_logicalRepresentative v b) =
      if CSS.logicalParity x && b then -1 else 1 := by
  cases b
  · simp only [Bool.and_false, Bool.false_eq_true, if_false]
    change sign (x ⬝ᵥ (0 : BinaryWord (Fin (7 ^ v)))) = 1
    simp
  · have hSum : x ⬝ᵥ cvqcPrivate1_logicalRepresentative v true = ∑ i, x i := by
      simp [dotProduct, cvqcPrivate1_logicalRepresentative]
    rw [hSum]
    change sign (∑ i, x i) = if decide ((∑ i, x i) = 1) && true then -1 else 1
    have hCases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hCases (∑ i, x i) with h | h <;> simp [h]

private theorem cvqcPrivate1_sqrtTwo_mul_hadamard (a b : Bool) :
    (Real.sqrt 2 : ℂ) * hadamard a b = if a && b then -1 else 1 := by
  cases a <;> cases b <;> simp [hadamard]

/-- The physical X-basis amplitude vanishes off the strict decoder's support. On that
support the reference amplitudes are the ideal logical Hadamard row times a common scalar. -/
theorem fourier_steaneData {Ref : Type*} (v : ℕ) (ψ : Bool → Ref → ℂ)
    (x : BinaryWord (Fin (7 ^ v))) (r : Ref) :
    fourier (fun y s => ∑ b : Bool, (CSS.logicalState v b).ofLp (bitsOfZMod y) * ψ b s) x r =
      if x ∈ binDual (Steane.checks v) then
        (plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v *
          (Fintype.card (Steane.checks v) : ℂ) * (Real.sqrt 2 : ℂ)) *
          ∑ b : Bool, hadamard (CSS.logicalParity x) b * ψ b r else 0 := by
  have hLinear :
      fourier (fun y s => ∑ b : Bool, (CSS.logicalState v b).ofLp (bitsOfZMod y) * ψ b s) x r =
        ∑ b : Bool, fourier (fun y (_ : Unit) =>
          (CSS.logicalState v b).ofLp (bitsOfZMod y)) x () * ψ b r := by
    unfold fourier
    calc
      _ = plusTrapScale (Fin (7 ^ v)) * ∑ b : Bool, ∑ y : BinaryWord (Fin (7 ^ v)),
            sign (x ⬝ᵥ y) * ((CSS.logicalState v b).ofLp (bitsOfZMod y) * ψ b r) := by
        apply congrArg (plusTrapScale (Fin (7 ^ v)) * ·)
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        simp only [mul_assoc, Finset.sum_mul]
  rw [hLinear]
  by_cases hx : x ∈ binDual (Steane.checks v)
  · simp only [fourier_logicalState, if_pos hx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [cvqcPrivate1_logicalRepresentative_sign, ← cvqcPrivate1_sqrtTwo_mul_hadamard]
    ring
  · simp only [fourier_logicalState, if_neg hx, zero_mul, Finset.sum_const_zero]


def zeroPart {ι : Type*} (a : Block ι) : BinaryWord ι := fun i => a (1, i)

def plusPart {ι : Type*} (a : Block ι) : BinaryWord ι := fun i => a (2, i)

def splitBlock (ι : Type*) : Block ι ≃ BinaryWord ι × BinaryWord ι × BinaryWord ι where
  toFun a := (dataPart a, zeroPart a, plusPart a)
  invFun p i := (![p.1 i.2, p.2.1 i.2, p.2.2 i.2] : Fin 3 → ZMod 2) i.1
  left_inv a := by
    funext ⟨d, i⟩
    fin_cases d <;> rfl
  right_inv p := rfl

private theorem cvqcPrivate1_dotProduct_block {ι : Type*} [Fintype ι] (a b : Block ι) :
    a ⬝ᵥ b = dataPart a ⬝ᵥ dataPart b + zeroPart a ⬝ᵥ zeroPart b + plusPart a ⬝ᵥ plusPart b := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, dataPart, zeroPart, plusPart]

theorem zeroTraps_iff {ι : Type*} (a : Block ι) : zeroTraps a ↔ zeroPart a = 0 := by
  rw [funext_iff]
  rfl

/-- Append one ideal zero trap and one ideal plus trap per physical data coordinate. -/
noncomputable def attachTraps {ι Ref : Type*} [Fintype ι]
    (ψ : BinaryWord ι → Ref → ℂ) (a : Block ι) (r : Ref) : ℂ :=
  if zeroTraps a then plusTrapScale ι * ψ (dataPart a) r else 0

theorem character_sum_all (n : ℕ) (x : BinaryWord (Fin n)) :
    (∑ y : BinaryWord (Fin n), sign (x ⬝ᵥ y)) =
      if x = 0 then (Fintype.card (BinaryWord (Fin n)) : ℂ) else 0 := by
  let C : Submodule (ZMod 2) (BinaryWord (Fin n)) := ⊤
  let e : C ≃ BinaryWord (Fin n) :=
    { toFun := Subtype.val
      invFun := fun w => ⟨w, Submodule.mem_top⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hTop : x ∈ binDual C ↔ x = 0 := by
    constructor
    · intro hx
      have h : ∀ w ∈ C, w ⬝ᵥ x = 0 := hx
      funext i
      simpa only [single_dotProduct, one_mul, Pi.zero_apply] using h (Pi.single i 1) Submodule.mem_top
    · rintro rfl
      exact (binDual C).zero_mem
  have hSum := Fintype.sum_equiv e (fun c => sign ((c : BinaryWord (Fin n)) ⬝ᵥ x))
    (fun y => sign (x ⬝ᵥ y)) (fun _ => congrArg sign (dotProduct_comm _ _))
  rw [← hSum, character_sum, hTop, Fintype.card_congr e]
  by_cases hx : x = 0 <;> simp [hx]

/-- In the X basis the original plus traps must be zero. The original zero traps contribute
only a common amplitude, leaving the Fourier transform of the encoded data. -/
theorem fourier_attachTraps {Ref : Type*} (n : ℕ)
    (ψ : BinaryWord (Fin n) → Ref → ℂ) (a : Block (Fin n)) (r : Ref) :
    fourier (attachTraps ψ) a r =
      if plusPart a = 0 then
        plusTrapScale (Fin 3 × Fin n) * (Fintype.card (BinaryWord (Fin n)) : ℂ) * fourier ψ (dataPart a) r
      else 0 := by
  have hTerm (w : Block (Fin n)) :
      sign (a ⬝ᵥ w) * attachTraps ψ w r =
        if zeroPart w = 0 then
          sign (dataPart a ⬝ᵥ dataPart w) * (plusTrapScale (Fin n) * ψ (dataPart w) r) *
            sign (plusPart a ⬝ᵥ plusPart w) else 0 := by
    by_cases hw : zeroPart w = 0
    · simp only [attachTraps, zeroTraps_iff, cvqcPrivate1_dotProduct_block, hw, if_true, dotProduct_zero,
        add_zero, sign_add]
      ring
    · simp only [attachTraps, zeroTraps_iff, if_neg hw, mul_zero]
  unfold fourier
  calc
    _ = plusTrapScale (Fin 3 × Fin n) * ∑ d : BinaryWord (Fin n), ∑ z : BinaryWord (Fin n),
        ∑ p : BinaryWord (Fin n), if z = 0 then sign (dataPart a ⬝ᵥ d) *
          (plusTrapScale (Fin n) * ψ d r) * sign (plusPart a ⬝ᵥ p) else 0 := by
      apply congrArg (plusTrapScale (Fin 3 × Fin n) * ·)
      have hSplit := Fintype.sum_equiv (splitBlock (Fin n))
        (fun w => sign (a ⬝ᵥ w) * attachTraps ψ w r)
        (fun p => if p.2.1 = 0 then sign (dataPart a ⬝ᵥ p.1) *
          (plusTrapScale (Fin n) * ψ p.1 r) * sign (plusPart a ⬝ᵥ p.2.2) else 0) hTerm
      rw [hSplit, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro d _
      rw [Fintype.sum_prod_type]
    _ = plusTrapScale (Fin 3 × Fin n) * ∑ d : BinaryWord (Fin n),
        (sign (dataPart a ⬝ᵥ d) * (plusTrapScale (Fin n) * ψ d r)) *
          ∑ p : BinaryWord (Fin n), sign (plusPart a ⬝ᵥ p) := by
      apply congrArg (plusTrapScale (Fin 3 × Fin n) * ·)
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
    _ = _ := by
      simp only [character_sum_all]
      by_cases hPlus : plusPart a = 0
      · have hFactor :
            (∑ d, sign (dataPart a ⬝ᵥ d) * (plusTrapScale (Fin n) * ψ d r)) =
              plusTrapScale (Fin n) * ∑ d, sign (dataPart a ⬝ᵥ d) * ψ d r := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
        simp only [if_pos hPlus, ← Finset.sum_mul, hFactor]
        ring
      · simp only [if_neg hPlus, mul_zero, Finset.sum_const_zero]

/-- Decode the raw X report by removing the Z mask and checking the plus traps. -/
noncomputable def decodeRawX {ι : Type*} (decode : BinaryWord ι → Option Bool)
    (π : Equiv.Perm (Fin 3 × ι)) (p : Pad (Fin 3 × ι)) (raw : Block ι) : Option Bool :=
  let a := rawXIndex π p raw
  if plusPart a = 0 then decode (dataPart a) else none

/-- Scalar carried by a raw, accepted transversal X-basis report. -/
noncomputable def xBranchScale (v : ℕ) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) : ℂ :=
  sign (raw ⬝ᵥ p.x) * plusTrapScale (Fin 3 × Fin (7 ^ v)) *
    (Fintype.card (BinaryWord (Fin (7 ^ v))) : ℂ) * plusTrapScale (Fin (7 ^ v)) *
    CSS.logicalNormalization v * (Fintype.card (Steane.checks v) : ℂ) * (Real.sqrt 2 : ℂ)

/-- All raw X reports on an honest encoded block have the decoded ideal logical outcome.
On each report the retained amplitudes equal the matching logical Hadamard branch times a
report-dependent scalar coming from the removed traps, the pad and the code normalization. -/
theorem decodeRawX_branch {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v)))
    (p : Pad (Fin 3 × Fin (7 ^ v))) (ψ : Bool → Ref → ℂ)
    (raw : Block (Fin (7 ^ v))) (r : Ref) :
    fourier (encrypt π p (encodeWithTraps v ψ)) raw r =
      match decodeRawX (strictDecX (Steane.checks v)) π p raw with
      | none => 0
      | some b => xBranchScale v p raw * ∑ d : Bool, hadamard b d * ψ d r := by
  unfold xBranchScale
  let a := rawXIndex π p raw
  let c := dataPart a
  have hAttach : encodeWithTraps v ψ =
      attachTraps (fun y s => ∑ b : Bool, (CSS.logicalState v b).ofLp (bitsOfZMod y) * ψ b s) := rfl
  rw [fourier_encrypt, hAttach, fourier_attachTraps, decodeRawX]
  dsimp only
  by_cases hTrap : plusPart (rawXIndex π p raw) = 0
  · rw [if_pos hTrap, if_pos hTrap, fourier_steaneData]
    by_cases hCode : c ∈ binDual (Steane.checks v)
    · have hCheck : ∀ w ∈ Steane.checks v, w ⬝ᵥ c = 0 := hCode
      have hParity : decide ((fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ⬝ᵥ c = 1) = CSS.logicalParity c := by
        change decide ((fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ⬝ᵥ c = 1) = decide ((∑ i, c i) = 1)
        simp [dotProduct]
      rw [if_pos hCode, strictDecX, if_pos hCheck, hParity]
      ring
    · have hCheck : ¬ ∀ w ∈ Steane.checks v, w ⬝ᵥ c = 0 := hCode
      rw [if_neg hCode, strictDecX, if_neg hCheck]
      simp
  · simp only [if_neg hTrap, mul_zero]


private theorem cvqcPrivate1_dotBits_bitsOfZMod {n : ℕ} (a b : BinaryWord (Fin n)) :
    dotBits (bitsOfZMod a) (bitsOfZMod b) = decide (a ⬝ᵥ b = 1) := by
  have hMul : ∀ x y : ZMod 2, (decide (x = 1) && decide (y = 1)) = decide (x * y = 1) := by decide
  have hAdd : ∀ x y : ZMod 2, (decide (x = 1)) + (decide (y = 1)) = decide (x + y = 1) := by decide
  have hSum (s : Finset (Fin n)) :
      (∑ i ∈ s, decide (a i * b i = 1)) = decide ((∑ i ∈ s, a i * b i) = 1) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, ih, hAdd]
  simp only [dotBits, bitsOfZMod, hMul, dotProduct]
  exact hSum Finset.univ

/-- The amplitude Fourier transform is the repository's actual transversal Hadamard matrix
after the binary-coordinate relabeling. -/
theorem fourier_eq_hadamardN {n : ℕ} {Ref : Type*}
    (ψ : BinaryWord (Fin n) → Ref → ℂ) (a : BinaryWord (Fin n)) (r : Ref) :
    fourier ψ a r = (hadamardN n *ᵥ fun b => ψ ((bitsEquiv n).symm b) r) (bitsOfZMod a) := by
  unfold fourier
  rw [Finset.mul_sum]
  change (∑ w, plusTrapScale (Fin n) * (sign (a ⬝ᵥ w) * ψ w r)) =
    ∑ b, hadamardN n (bitsOfZMod a) b * ψ ((bitsEquiv n).symm b) r
  refine Fintype.sum_equiv (bitsEquiv n) _ _ ?_
  intro w
  rw [Equiv.symm_apply_apply]
  simp only [bitsEquiv_apply, hadamardN, Matrix.of_apply, cvqcPrivate1_dotBits_bitsOfZMod, dotProduct_comm w a]
  have hCases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hCases (a ⬝ᵥ w) with h | h <;>
    simp [plusTrapScale, h, Complex.ofReal_pow, Complex.ofReal_inv]

/-- Relabeling the wires commutes with the product Hadamard transform. -/
theorem fourier_relabel {ι κ Ref : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (ψ : BinaryWord κ → Ref → ℂ) (a : BinaryWord ι) (r : Ref) :
    fourier (fun w s => ψ (w ∘ e.symm) s) a r = fourier ψ (a ∘ e.symm) r := by
  have hScale : plusTrapScale ι = plusTrapScale κ := by
    rw [plusTrapScale, plusTrapScale, Fintype.card_congr e]
  unfold fourier
  rw [hScale]
  apply congrArg (plusTrapScale κ * ·)
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (ZMod 2))) _ _ ?_
  intro w
  change sign (a ⬝ᵥ w) * ψ (w ∘ e.symm) r =
    sign ((a ∘ e.symm) ⬝ᵥ (w ∘ e.symm)) * ψ (w ∘ e.symm) r
  rw [show (a ∘ e.symm) ⬝ᵥ (w ∘ e.symm) = a ⬝ᵥ w from
    Equiv.sum_comp e.symm (fun i => a i * w i)]

/-- In the concatenation order of the three register parts, the X-basis readout is the
actual (3n)-wire Hadamard followed by a computational-basis report. -/
theorem fourier_trapBlock_eq_hadamardN {Ref : Type*} (n : ℕ)
    (ψ : Block (Fin n) → Ref → ℂ) (a : Block (Fin n)) (r : Ref) :
    let e : Fin 3 × Fin n ≃ Fin (3 * n) := finProdFinEquiv
    fourier ψ a r = (hadamardN (3 * n) *ᵥ
      fun v => ψ (((bitsEquiv (3 * n)).symm v) ∘ e) r) (bitsOfZMod (a ∘ e.symm)) := by
  let e : Fin 3 × Fin n ≃ Fin (3 * n) := finProdFinEquiv
  have h := fourier_relabel e (fun w s => ψ (w ∘ e) s) a r
  have hWire (w : Block (Fin n)) : (w ∘ e.symm) ∘ e = w := by
    funext i
    simp
  simp only [hWire] at h
  exact h.trans (fourier_eq_hadamardN _ _ _)

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TrapCodeReportAggregation


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- The unnormalized branch after measuring a report and retaining only its decoded label. -/
noncomputable def reportDensity {Ω Ref β : Type*} [Fintype Ω]
    (decode : Ω → Option β) (f : Ω → Ref → ℂ) (b : β) (r s : Ref) : ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a => decode a = some b), f a r * star (f a s)

/-- The total squared weight of the raw amplitudes assigned to one decoded label. -/
noncomputable def reportWeight {Ω β : Type*} [Fintype Ω]
    (decode : Ω → Option β) (scale : Ω → ℂ) (b : β) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => decode a = some b), ‖scale a‖ ^ 2

theorem reportWeight_eq_sum_ite {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (decode : Ω → Option β) (scale : Ω → ℂ) (b : β) :
    reportWeight decode scale b =
      ∑ a, if decode a = some b then ‖scale a‖ ^ 2 else 0 := by
  rw [reportWeight, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : decode a = some b <;> simp [h]

/-- Erasing the raw record preserves coherence within the accepted logical branch. -/
theorem reportDensity_of_scalars {Ω Ref β : Type*} [Fintype Ω]
    (decode : Ω → Option β) (f : Ω → Ref → ℂ) (scale : Ω → ℂ) (ψ : β → Ref → ℂ)
    (b : β) (h : ∀ a, decode a = some b → ∀ r, f a r = scale a * ψ b r)
    (hscale : reportWeight decode scale b = 1)
    (r s : Ref) : reportDensity decode f b r s = ψ b r * star (ψ b s) := by
  unfold reportDensity
  unfold reportWeight at hscale
  calc
    _ = ∑ a ∈ Finset.univ.filter (fun a => decode a = some b),
        (↑(‖scale a‖ ^ 2) : ℂ) * (ψ b r * star (ψ b s)) := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      rw [h a ha' r, h a ha' s, star_mul]
      rw [Complex.sq_norm, ← Complex.mul_conj]
      change (scale a * ψ b r) * (star (ψ b s) * star (scale a)) =
        (scale a * star (scale a)) * (ψ b r * star (ψ b s))
      ring
    _ = _ := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, hscale, Complex.ofReal_one, one_mul]

private theorem cvqcPrivate2_sign_norm (x : ZMod 2) : ‖sign x‖ = 1 := by
  have hx : x = 0 ∨ x = 1 := by decide +revert
  rcases hx with hx | hx <;> simp [hx, sign]

/-- Encryption permutes physical basis vectors and multiplies by unit phases. -/
theorem encrypt_preserves_weight {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) (p : Pad ι) (ψ : BinaryWord ι → Ref → ℂ) (r : Ref) :
    (∑ a, ‖encrypt π p ψ a r‖ ^ 2) = ∑ a, ‖ψ a r‖ ^ 2 := by
  simp only [encrypt, norm_mul, cvqcPrivate2_sign_norm, one_mul]
  exact Equiv.sum_comp (unpadEquiv π p.x) (fun a => ‖ψ a r‖ ^ 2)

private theorem cvqcPrivate2_wordCard {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Fintype.card (BinaryWord ι) = 2 ^ Fintype.card ι := by
  simp only [BinaryWord, Fintype.card_fun, ZMod.card]

private theorem cvqcPrivate2_plusTrapScale_weight {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖plusTrapScale ι‖ ^ 2 * (Fintype.card (BinaryWord ι) : ℝ) = 1 := by
  have hroot : ‖(↑(Real.sqrt 2) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [plusTrapScale, norm_pow, ← pow_mul, mul_comm (Fintype.card ι) 2, pow_mul,
    hroot, cvqcPrivate2_wordCard, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

/-- Appending normalized zero and plus traps preserves Born weight. -/
theorem attachTraps_preserves_weight {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : BinaryWord ι → Ref → ℂ) (r : Ref) :
    (∑ a, ‖attachTraps ψ a r‖ ^ 2) = ∑ a, ‖ψ a r‖ ^ 2 := by
  let e := splitBlock ι
  rw [← Equiv.sum_comp e.symm (fun a => ‖attachTraps ψ a r‖ ^ 2)]
  simp only [Fintype.sum_prod_type, attachTraps, zeroTraps_iff]
  apply Finset.sum_congr rfl
  intro a _
  have he (z w : BinaryWord ι) : zeroPart (e.symm (a, z, w)) = z ∧
      dataPart (e.symm (a, z, w)) = a := by
    have h := e.apply_symm_apply (a, z, w)
    exact ⟨congrArg (fun p => p.2.1) h, congrArg Prod.fst h⟩
  simp only [(he _ _).1, (he _ _).2, apply_ite (fun u : ℂ => ‖u‖ ^ 2),
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul, mul_pow]
  rw [← mul_assoc, mul_comm (Fintype.card (BinaryWord ι) : ℝ),
    cvqcPrivate2_plusTrapScale_weight, one_mul]

private theorem cvqcPrivate2_logicalState_weight (v : ℕ) (b : Bool) :
    (∑ a : BinaryWord (Fin (7 ^ v)),
      ‖(CSS.logicalState v b).ofLp (bitsOfZMod a)‖ ^ 2) = 1 := by
  rw [show (∑ a : BinaryWord (Fin (7 ^ v)),
        ‖(CSS.logicalState v b).ofLp (bitsOfZMod a)‖ ^ 2) =
      ∑ a, ‖(CSS.logicalState v b).ofLp a‖ ^ 2 from
      Equiv.sum_comp (bitsEquiv (7 ^ v)) (fun a => ‖(CSS.logicalState v b).ofLp a‖ ^ 2)]
  rw [← EuclideanSpace.norm_sq_eq, CSS.logicalState_norm, one_pow]

/-- The Steane encoding followed by appending ideal traps is an isometry on amplitudes. -/
theorem encodeWithTraps_preserves_weight {Ref : Type*} (v : ℕ) (ψ : Bool → Ref → ℂ) (r : Ref) :
    (∑ a, ‖encodeWithTraps v ψ a r‖ ^ 2) = ∑ b, ‖ψ b r‖ ^ 2 := by
  change (∑ a, ‖attachTraps
    (fun y t => ∑ b, (CSS.logicalState v b).ofLp (bitsOfZMod y) * ψ b t) a r‖ ^ 2) = _
  rw [attachTraps_preserves_weight]
  calc
    _ = ∑ a : BinaryWord (Fin (7 ^ v)), ∑ b : Bool,
        ‖(CSS.logicalState v b).ofLp (bitsOfZMod a)‖ ^ 2 * ‖ψ b r‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ binDual (Steane.checks v)
      · cases hparity : CSS.logicalParity a <;>
          simp [CSS.logicalState_amplitude, ha, hparity, mul_pow]
      · simp [CSS.logicalState_amplitude, ha]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_mul, cvqcPrivate2_logicalState_weight, one_mul]

private theorem cvqcPrivate2_character_sum_word {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : BinaryWord ι) :
    (∑ y : BinaryWord ι, sign (x ⬝ᵥ y)) =
      if x = 0 then (Fintype.card (BinaryWord ι) : ℂ) else 0 := by
  let e := Fintype.equivFin ι
  let f : BinaryWord ι ≃ BinaryWord (Fin (Fintype.card ι)) :=
    Equiv.arrowCongr e (Equiv.refl (ZMod 2))
  rw [Fintype.sum_equiv f _ (fun y => sign (f x ⬝ᵥ y)) gt]
  · rw [character_sum_all, ← Fintype.card_congr f]
    have hzero : f x = 0 ↔ x = 0 := by
      change f x = f 0 ↔ x = 0
      exact f.injective.eq_iff
    simp only [hzero]
  where
  gt (y) : sign (x ⬝ᵥ y) =
      sign ((Equiv.arrowCongr (Fintype.equivFin ι) (Equiv.refl (ZMod 2)) x) ⬝ᵥ
        (Equiv.arrowCongr (Fintype.equivFin ι) (Equiv.refl (ZMod 2)) y)) := by
    congr 1
    exact (Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => x i * y i)).symm

private theorem cvqcPrivate2_sign_star (x : ZMod 2) : star (sign x) = sign x := by
  have hx : x = 0 ∨ x = 1 := by decide +revert
  rcases hx with hx | hx <;> simp [hx, sign]

private theorem cvqcPrivate2_word_add_eq_zero {ι : Type*} (x y : BinaryWord ι) : x + y = 0 ↔ x = y := by
  have h (a b : ZMod 2) : a + b = 0 ↔ a = b := by decide +revert
  rw [funext_iff, funext_iff]
  exact forall_congr' fun i => h (x i) (y i)

private theorem cvqcPrivate2_weight_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) (ψ : α → ℂ) :
    (∑ a, ‖(U *ᵥ ψ) a‖ ^ 2) = ∑ a, ‖ψ a‖ ^ 2 := by
  have h (φ : α → ℂ) : (∑ a, ‖φ a‖ ^ 2) = (star φ ⬝ᵥ φ).re := by
    simp [dotProduct, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [h, h, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- The actual transversal X basis rotation is an isometry on arbitrary
physical packet amplitudes. -/
theorem physicalFourierMatrix_isometry {ι : Type*} [Fintype ι] [DecidableEq ι] :
    let U : Matrix (BinaryWord ι) (BinaryWord ι) ℂ := fun a b => plusTrapScale ι * sign (a ⬝ᵥ b)
    Uᴴ * U = 1 := by
  let U : Matrix (BinaryWord ι) (BinaryWord ι) ℂ := fun a b => plusTrapScale ι * sign (a ⬝ᵥ b)
  change Uᴴ * U = 1
  ext a b
  rw [Matrix.mul_apply]
  calc
    _ = (plusTrapScale ι * star (plusTrapScale ι)) * ∑ k : BinaryWord ι,
        sign ((a + b) ⬝ᵥ k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.conjTranspose_apply]
      change star (plusTrapScale ι * sign (k ⬝ᵥ a)) * (plusTrapScale ι * sign (k ⬝ᵥ b)) = _
      rw [star_mul, cvqcPrivate2_sign_star, add_dotProduct, sign_add, dotProduct_comm a k, dotProduct_comm b k]
      ring
    _ = _ := by
      simp only [cvqcPrivate2_character_sum_word (a + b), cvqcPrivate2_word_add_eq_zero, Matrix.one_apply]
      by_cases hab : a = b
      · simp only [if_pos hab]
        change plusTrapScale ι * (starRingEnd ℂ) (plusTrapScale ι) * _ = _
        rw [Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            cvqcPrivate2_plusTrapScale_weight, Complex.ofReal_one]
      · simp [hab]

/-- Measuring in the transversal X basis preserves total Born weight. -/
theorem fourier_preserves_weight {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : BinaryWord ι → Ref → ℂ) (r : Ref) :
    (∑ a, ‖fourier ψ a r‖ ^ 2) = ∑ a, ‖ψ a r‖ ^ 2 := by
  let U : Matrix (BinaryWord ι) (BinaryWord ι) ℂ := fun a b => plusTrapScale ι * sign (a ⬝ᵥ b)
  have hU : Uᴴ * U = 1 := physicalFourierMatrix_isometry
  have hv (a : BinaryWord ι) : (U *ᵥ (fun x => ψ x r)) a = fourier ψ a r := by
    simp only [Matrix.mulVec, dotProduct, U, fourier, Finset.mul_sum, mul_assoc]
  simpa only [hv] using cvqcPrivate2_weight_mulVec U hU (fun x => ψ x r)

/-- Scalar carried by a raw, accepted transversal Z-basis report. -/
noncomputable def zBranchScale (v : ℕ) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) : ℂ :=
  sign (p.z ⬝ᵥ (raw + p.x)) * plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v

/-- A calibration amplitude with one certain decoded result determines its total raw weight. -/
theorem reportScalars_weight {Ω β : Type*} [Fintype Ω]
    (decode : Ω → Option β) (a scale : Ω → ℂ) (b : β)
    (ha : ∀ t, a t = if decode t = some b then scale t else 0)
    (ha' : (∑ t, ‖a t‖ ^ 2) = 1) :
    reportWeight decode scale b = 1 := by
  simpa only [reportWeight, ha, Finset.sum_filter, apply_ite (fun z : ℂ => ‖z‖ ^ 2),
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using ha'

/-- All accepted Z records decoding to the same bit have total squared scalar weight one. -/
theorem zBranchScale_weight (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v)))
    (p : Pad (Fin 3 × Fin (7 ^ v))) (b : Bool) :
    reportWeight (decodeRawZ (strictDecZ (Steane.checks v)) π p) (zBranchScale v p) b = 1 := by
  let ψ : Bool → Unit → ℂ := fun d _ => if d = b then 1 else 0
  refine reportScalars_weight _ (fun raw => encrypt π p (encodeWithTraps v ψ) raw ()) _ b ?_ ?_
  · intro raw
    rw [decodeRawZ_branch]
    cases h : decodeRawZ (strictDecZ (Steane.checks v)) π p raw <;> simp [ψ, zBranchScale]
  · rw [encrypt_preserves_weight, encodeWithTraps_preserves_weight]
    cases b <;> simp [ψ]

/-- All accepted X records decoding to the same bit have total squared scalar weight one. -/
theorem xBranchScale_weight (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v)))
    (p : Pad (Fin 3 × Fin (7 ^ v))) (b : Bool) :
    reportWeight (decodeRawX (strictDecX (Steane.checks v)) π p) (xBranchScale v p) b = 1 := by
  let ψ : Bool → Unit → ℂ := fun d _ => hadamard d b
  have hψ (d : Bool) : (∑ e, hadamard d e * ψ e ()) = if d = b then 1 else 0 := by
    change (hadamard * hadamard) d b = _
    rw [hadamard_mul_self, Matrix.one_apply]
  refine reportScalars_weight _
    (fun raw => fourier (encrypt π p (encodeWithTraps v ψ)) raw ()) _ b ?_ ?_
  · intro raw
    rw [decodeRawX_branch]
    cases h : decodeRawX (strictDecX (Steane.checks v)) π p raw with
    | none => simp
    | some d =>
      dsimp only
      rw [hψ]
      by_cases hd : d = b <;> simp [hd]
  · rw [fourier_preserves_weight, encrypt_preserves_weight, encodeWithTraps_preserves_weight]
    have hU : hadamardᴴ * hadamard = 1 := by
      rw [show hadamardᴴ = hadamard by
        ext a c
        cases a <;> cases c <;> simp [hadamard, Complex.conj_ofReal, ← Complex.ofReal_inv]]
      exact hadamard_mul_self
    have hcol (a) : (hadamard *ᵥ fun d => if d = b then 1 else 0) a = hadamard a b := by
      simp [Matrix.mulVec, dotProduct]
    have hnorm : (∑ d : Bool, ‖(if d = b then (1 : ℂ) else 0)‖ ^ 2) = 1 := by
      cases b <;> simp
    simpa only [ψ, hcol, hnorm] using cvqcPrivate2_weight_mulVec hadamard hU (fun d => if d = b then 1 else 0)

theorem reportDensity_decodeRawZ {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (b : Bool) (r s : Ref) :
    reportDensity (decodeRawZ (strictDecZ (Steane.checks v)) π p)
      (encrypt π p (encodeWithTraps v ψ)) b r s = ψ b r * star (ψ b s) := by
  refine reportDensity_of_scalars _ _ (zBranchScale v p) ψ b ?_ (zBranchScale_weight v π p b) r s
  intro raw hb t
  rw [decodeRawZ_branch, hb]
  rfl

theorem reportDensity_decodeRawX {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (b : Bool) (r s : Ref) :
    reportDensity (decodeRawX (strictDecX (Steane.checks v)) π p)
      (fourier (encrypt π p (encodeWithTraps v ψ))) b r s =
      (∑ d, hadamard b d * ψ d r) * star (∑ d, hadamard b d * ψ d s) := by
  refine reportDensity_of_scalars _ _ (xBranchScale v p)
    (fun b t => ∑ d, hadamard b d * ψ d t) b ?_ (xBranchScale_weight v π p b) r s
  intro raw hb t
  rw [decodeRawX_branch, hb]

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ExactPauliExtraction


set_option autoImplicit false

namespace QSampVerif

open PauliBinary
open scoped Matrix Kronecker

private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2

/-- An exact representation of the binary X and Z observables on a Hilbert
space. The central commutator acts by the ordinary Pauli sign. -/
structure ExactPauliRepresentation (n : ℕ) (D : Type*) [Fintype D] [DecidableEq D] where
  X : cvqcPrivate3_Word n → Matrix D D ℂ
  Z : cvqcPrivate3_Word n → Matrix D D ℂ
  X_zero : X 0 = 1
  Z_zero : Z 0 = 1
  X_add : ∀ x y, X (x + y) = X x * X y
  Z_add : ∀ x y, Z (x + y) = Z x * Z y
  X_adjoint : ∀ x, (X x)ᴴ = X x
  Z_adjoint : ∀ z, (Z z)ᴴ = Z z
  Z_X : ∀ z x, Z z * X x = sign (z ⬝ᵥ x) • (X x * Z z)

namespace ExactPauliRepresentation

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

private theorem cvqcPrivate3_self_add {n : ℕ} (x : cvqcPrivate3_Word n) : x + x = 0 := by
  funext i
  exact CharTwo.add_eq_zero.mpr (rfl : x i = x i)

private theorem cvqcPrivate3_count_ne_zero : (Fintype.card (cvqcPrivate3_Word n) : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := cvqcPrivate3_Word n)).ne'

/-- Project onto the common plus eigenspace of the represented Z words. -/
noncomputable def zeroProjector (r : ExactPauliRepresentation n D) : Matrix D D ℂ :=
  (Fintype.card (cvqcPrivate3_Word n) : ℂ)⁻¹ • ∑ z, r.Z z

theorem zeroProjector_adjoint (r : ExactPauliRepresentation n D) :
    r.zeroProjectorᴴ = r.zeroProjector := by
  unfold zeroProjector
  simp only [Matrix.conjTranspose_smul, star_inv₀, star_natCast, Matrix.conjTranspose_sum, r.Z_adjoint]

theorem zeroProjector_mul_Z (r : ExactPauliRepresentation n D) (z : cvqcPrivate3_Word n) :
    r.zeroProjector * r.Z z = r.zeroProjector := by
  simp only [zeroProjector, Matrix.smul_mul, Matrix.sum_mul, ← r.Z_add]
  exact congrArg ((Fintype.card (cvqcPrivate3_Word n) : ℂ)⁻¹ • ·) (Equiv.sum_comp (Equiv.addRight z) r.Z)

theorem zeroProjector_square (r : ExactPauliRepresentation n D) :
    r.zeroProjector * r.zeroProjector = r.zeroProjector := by
  let M := r.zeroProjector
  change M * ((Fintype.card (cvqcPrivate3_Word n) : ℂ)⁻¹ • ∑ z, r.Z z) = M
  simp only [Matrix.mul_smul, Matrix.mul_sum, show ∀ z, M * r.Z z = M from r.zeroProjector_mul_Z,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [smul_smul, inv_mul_cancel₀ (cvqcPrivate3_count_ne_zero (n := n)), one_smul]

private theorem cvqcPrivate3_X_mul_Z_mul_X (r : ExactPauliRepresentation n D) (x z : cvqcPrivate3_Word n) :
    r.X x * r.Z z * r.X x = sign (z ⬝ᵥ x) • r.Z z := by
  rw [Matrix.mul_assoc, r.Z_X, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← r.X_add, cvqcPrivate3_self_add, r.X_zero, Matrix.one_mul]

private theorem cvqcPrivate3_Z_character (r : ExactPauliRepresentation n D) (z : cvqcPrivate3_Word n) :
    (∑ x : cvqcPrivate3_Word n, sign (z ⬝ᵥ x)) = if z = 0 then (Fintype.card (cvqcPrivate3_Word n) : ℂ) else 0 := by
  simpa only [dotProduct_comm] using sum_sign_pairing z

/-- Translating the zero eigenspace through all X words produces the full
identity. This identifies the correct normalization without a dimension guess. -/
theorem translatedZeroProjector_sum (r : ExactPauliRepresentation n D) :
    (∑ x, r.X x * r.zeroProjector * r.X x) = 1 := by
  simp only [zeroProjector, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    cvqcPrivate3_X_mul_Z_mul_X, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, cvqcPrivate3_Z_character r, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, r.Z_zero, smul_smul, inv_mul_cancel₀ (cvqcPrivate3_count_ne_zero (n := n)), one_smul]

/-- The exact extractor records which computational-basis label is brought
back to the zero eigenspace. The unmeasured degeneracy stays in the last factor. -/
noncomputable def extract (r : ExactPauliRepresentation n D) : Matrix (cvqcPrivate3_Word n × D) D ℂ :=
  Matrix.of fun i j => (r.zeroProjector * r.X i.1) i.2 j

theorem extract_isometry (r : ExactPauliRepresentation n D) :
    r.extractᴴ * r.extract = 1 := by
  have hGram : r.extractᴴ * r.extract =
      ∑ x : cvqcPrivate3_Word n, (r.zeroProjector * r.X x)ᴴ * (r.zeroProjector * r.X x) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, extract, Matrix.of_apply,
      Matrix.sum_apply, Fintype.sum_prod_type]
  rw [hGram]
  simp only [Matrix.conjTranspose_mul, r.X_adjoint, r.zeroProjector_adjoint, Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc r.zeroProjector, r.zeroProjector_square, ← Matrix.mul_assoc (r.X _)]
  exact r.translatedZeroProjector_sum

/-- X acts as a translation on the extracted computational register. -/
theorem extract_X (r : ExactPauliRepresentation n D) (x : cvqcPrivate3_Word n) (ψ : D → ℂ)
    (y : cvqcPrivate3_Word n) (j : D) :
    r.extract.mulVec ((r.X x).mulVec ψ) (y, j) = r.extract.mulVec ψ (y + x, j) := by
  have h (w : cvqcPrivate3_Word n) (v : D → ℂ) :
      r.extract.mulVec v (w, j) = (r.zeroProjector * r.X w).mulVec v j := rfl
  rw [h, h, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← r.X_add]

private theorem cvqcPrivate3_X_mul_Z (r : ExactPauliRepresentation n D) (x z : cvqcPrivate3_Word n) :
    r.X x * r.Z z = sign (z ⬝ᵥ x) • (r.Z z * r.X x) := by
  have hsign : sign (z ⬝ᵥ x) * sign (z ⬝ᵥ x) = 1 := by
    rw [← sign_add, CharTwo.add_eq_zero.mpr (rfl : z ⬝ᵥ x = z ⬝ᵥ x), sign_zero]
  rw [r.Z_X, smul_smul, hsign, one_smul]

/-- Z acts by the canonical binary character on the extracted register. -/
theorem extract_Z (r : ExactPauliRepresentation n D) (z : cvqcPrivate3_Word n) (ψ : D → ℂ)
    (y : cvqcPrivate3_Word n) (j : D) :
    r.extract.mulVec ((r.Z z).mulVec ψ) (y, j) =
      sign (z ⬝ᵥ y) * r.extract.mulVec ψ (y, j) := by
  have h (v : D → ℂ) :
      r.extract.mulVec v (y, j) = (r.zeroProjector * r.X y).mulVec v j := rfl
  rw [h, h, Matrix.mulVec_mulVec, Matrix.mul_assoc, r.cvqcPrivate3_X_mul_Z,
    Matrix.mul_smul, ← Matrix.mul_assoc, r.zeroProjector_mul_Z,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

end ExactPauliRepresentation

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ExtendedPauliExtraction


set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms QAlgorithms.Stabilizer PauliBinary
open scoped Matrix

private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2

private theorem cvqcPrivate4_bit_add (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide +revert

private theorem cvqcPrivate4_basisWord_add {n : ℕ} (a b : cvqcPrivate4_Word n) :
    bitsOfZMod (a + b) = fun i => xor (bitsOfZMod a i) (bitsOfZMod b i) := by
  funext i
  exact cvqcPrivate4_bit_add (a i) (b i)

private theorem cvqcPrivate4_basisWord_zero (n : ℕ) : bitsOfZMod (0 : cvqcPrivate4_Word n) = fun _ => false := by
  funext i
  rfl

private def cvqcPrivate4_twiceBit : ZMod 2 →+ ZMod 4 where
  toFun a := if a = 0 then 0 else 2
  map_zero' := rfl
  map_add' := by decide

private theorem cvqcPrivate4_twiceBit_product (a b : ZMod 2) :
    cvqcPrivate4_twiceBit (a * b) = ((2 * ((decide (a = 1) && decide (b = 1)).toNat) : ℕ) : ZMod 4) := by
  decide +revert

private theorem cvqcPrivate4_twiceBit_pairing {n : ℕ} (a b : cvqcPrivate4_Word n) :
    cvqcPrivate4_twiceBit (a ⬝ᵥ b) = ∑ i, ((2 * ((bitsOfZMod a i && bitsOfZMod b i).toNat) : ℕ) : ZMod 4) := by
  unfold dotProduct
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => cvqcPrivate4_twiceBit_product _ _

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

private theorem cvqcPrivate4_central_twiceBit (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hCentral : ρ (central n 2) = -1) (a : ZMod 2) :
    ρ (central n (cvqcPrivate4_twiceBit a)) = sign a • (1 : Matrix D D ℂ) := by
  by_cases ha : a = 0
  · subst a
    change ρ 1 = sign 0 • (1 : Matrix D D ℂ)
    rw [map_one, sign_zero, one_smul]
  · have hb : a = 1 := (show a = 0 ∨ a = 1 from by decide +revert).resolve_left ha
    subst a
    change ρ (central n 2) = sign 1 • (1 : Matrix D D ℂ)
    rw [hCentral, sign_one, neg_one_smul]

private theorem cvqcPrivate4_xWord_inv {n : ℕ} (a : Qubits n) : (xWord a)⁻¹ = xWord a := by
  apply inv_eq_of_mul_eq_one_right
  rw [xWord_mul]
  have h : (fun i => xor (a i) (a i)) = fun _ => false := by funext i; cases a i <;> rfl
  rw [h]
  rfl

private theorem cvqcPrivate4_zWord_inv {n : ℕ} (a : Qubits n) : (zWord a)⁻¹ = zWord a := by
  apply inv_eq_of_mul_eq_one_right
  rw [zWord_mul]
  have h : (fun i => xor (a i) (a i)) = fun _ => false := by funext i; cases a i <;> rfl
  rw [h]
  rfl

/-- On a sector where the central square acts as minus identity, the actual
extended Pauli group representation has the exact X/Z extraction relations. -/
def toExactPauli (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    ExactPauliRepresentation n D where
  X x := ρ (xWord (bitsOfZMod x))
  Z z := ρ (zWord (bitsOfZMod z))
  X_zero := by rw [cvqcPrivate4_basisWord_zero]; exact map_one ρ
  Z_zero := by rw [cvqcPrivate4_basisWord_zero]; exact map_one ρ
  X_add x y := by rw [cvqcPrivate4_basisWord_add, ← xWord_mul, map_mul]
  Z_add x y := by rw [cvqcPrivate4_basisWord_add, ← zWord_mul, map_mul]
  X_adjoint x := by rw [hAdjoint, cvqcPrivate4_xWord_inv]
  Z_adjoint z := by rw [hAdjoint, cvqcPrivate4_zWord_inv]
  Z_X z x := by
    rw [← map_mul, zWord_mul_xWord, ← cvqcPrivate4_twiceBit_pairing, map_mul,
      cvqcPrivate4_central_twiceBit ρ hCentral, Matrix.smul_mul, Matrix.one_mul, map_mul]

theorem extract_XZ_isometry (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdjoint : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) :
    (toExactPauli ρ hAdjoint hCentral).extractᴴ *
      (toExactPauli ρ hAdjoint hCentral).extract = 1 :=
  (toExactPauli ρ hAdjoint hCentral).extract_isometry

end QSampVerif.ExtendedPauli

end


