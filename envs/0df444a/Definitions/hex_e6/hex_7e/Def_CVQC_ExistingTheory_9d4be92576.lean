-- Prove2me | Definitions.hex_e6.hex_7e.Def_CVQC_ExistingTheory_9d4be92576
-- name    : CVQC_ExistingTheory_9d4be92576
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T15:55:55.877386+00:00
-- url     : https://prove2.me/theorems/e67e749c-3418-5f76-91d6-70dd521986bf
-- title:
--   Concatenated Steane check spaces, distance, and logical states
-- statement:
--   For depth $v$, the concatenated Steane code acts on $7^v$ qubits. The binary check space is defined recursively using seven inner blocks and the outer constraint on block parities. The corresponding CSS stabilizers have distance $3^v$. The logical basis is given by normalized superpositions over the two check-space cosets.
--
--   These definitions and structural identities supply the code model for the authentication mechanism and the encoder in the verification protocol.
--
--   Source modules: [QSampVerif_SteaneConcatenation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_SteaneConcatenation.lean), [QSampVerif_CSSDistance](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_CSSDistance.lean), [QSampVerif_CSSCodespace](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_CSSCodespace.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_SteaneConcatenation.lean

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

import Definitions.hex_a8.hex_05.Def_QSampVerif_SteaneBase
import Definitions.hex_95.hex_24.Def_QSampVerif_PauliBinary


section
-- LeanCVQC source module Definitions.QSampVerif_SteaneConcatenation


/-!
# Binary check spaces for concatenated Steane codes

The inner checks constrain each block to the inner binary dual. The outer
checks constrain the seven block parities. The dual has the same block
constraints and the outer dual condition on parities. This gives a recursive
syndrome test and an exact formula for the minimum weight of an odd dual word.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms
open scoped Matrix

private def cvqcPrivate1_ones {n : ℕ} : Fin n → ZMod 2 := fun _ => 1

private def cvqcPrivate1_parity {n : ℕ} (x : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i

private lemma cvqcPrivate1_dot_ones_eq_parity {n : ℕ} (x : Fin n → ZMod 2) : x ⬝ᵥ cvqcPrivate1_ones = cvqcPrivate1_parity x := by
  simp [cvqcPrivate1_ones, cvqcPrivate1_parity, dotProduct]

private lemma cvqcPrivate1_ones_dot_eq_parity {n : ℕ} (x : Fin n → ZMod 2) : cvqcPrivate1_ones ⬝ᵥ x = cvqcPrivate1_parity x := by
  rw [dotProduct_comm, cvqcPrivate1_dot_ones_eq_parity]

private lemma cvqcPrivate1_parity_add {n : ℕ} (x y : Fin n → ZMod 2) :
    cvqcPrivate1_parity (x + y) = cvqcPrivate1_parity x + cvqcPrivate1_parity y := by
  simp [cvqcPrivate1_parity, Finset.sum_add_distrib]

private lemma cvqcPrivate1_parity_smul {n : ℕ} (a : ZMod 2) (x : Fin n → ZMod 2) :
    cvqcPrivate1_parity (a • x) = a * cvqcPrivate1_parity x := by
  simp [cvqcPrivate1_parity, Finset.mul_sum]

private lemma cvqcPrivate1_parity_zero {n : ℕ} : cvqcPrivate1_parity (0 : Fin n → ZMod 2) = 0 := by simp [cvqcPrivate1_parity]

/-- Restrict a word to one of its seven consecutive blocks. -/
def block {n : ℕ} (x : Fin (7 * n) → ZMod 2) (i : Fin 7) : Fin n → ZMod 2 :=
  fun j => x (finProdFinEquiv (i, j))

private def cvqcPrivate1_pack {n : ℕ} (x : Fin 7 → Fin n → ZMod 2) : Fin (7 * n) → ZMod 2 :=
  fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp] private lemma cvqcPrivate1_block_pack {n : ℕ} (x : Fin 7 → Fin n → ZMod 2) (i : Fin 7) :
    block (cvqcPrivate1_pack x) i = x i := by
  ext j
  simp [block, cvqcPrivate1_pack]

/-- The seven logical parities of a word grouped into its inner blocks. -/
def blockParity {n : ℕ} (x : Fin (7 * n) → ZMod 2) : Fin 7 → ZMod 2 :=
  fun i => cvqcPrivate1_parity (block x i)

private lemma cvqcPrivate1_dot_blocks {n : ℕ} (x y : Fin (7 * n) → ZMod 2) :
    x ⬝ᵥ y = ∑ i, block x i ⬝ᵥ block y i := by
  rw [dotProduct, ← Equiv.sum_comp (finProdFinEquiv : Fin 7 × Fin n ≃ _)
    (fun j : Fin (7 * n) => x j * y j), Fintype.sum_prod_type]
  rfl

private lemma cvqcPrivate1_parity_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    cvqcPrivate1_parity x = cvqcPrivate1_parity (blockParity x) := by
  rw [← cvqcPrivate1_dot_ones_eq_parity, cvqcPrivate1_dot_blocks]
  exact Finset.sum_congr rfl fun i _ => cvqcPrivate1_dot_ones_eq_parity (block x i)

/-- One round of Steane concatenation. Each inner block must pass the inner checks, and
its logical parity participates in the seven-bit Steane check space. -/
def concatCheck {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin (7 * n) → ZMod 2) where
  carrier := {x | (∀ i : Fin 7, block x i ∈ binDual C) ∧ blockParity x ∈ checkSpace}
  zero_mem' := by
    change (∀ _ : Fin 7, (0 : Fin n → ZMod 2) ∈ binDual C) ∧
      (fun _ : Fin 7 => cvqcPrivate1_parity (0 : Fin n → ZMod 2)) ∈ checkSpace
    simp only [cvqcPrivate1_parity_zero]
    exact ⟨fun _ => (binDual C).zero_mem, checkSpace.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx, hpx⟩ ⟨hy, hpy⟩
    change (∀ i : Fin 7, block x i + block y i ∈ binDual C) ∧
      (fun i : Fin 7 => cvqcPrivate1_parity (block x i + block y i)) ∈ checkSpace
    simp only [cvqcPrivate1_parity_add]
    exact ⟨fun i => (binDual C).add_mem (hx i) (hy i), checkSpace.add_mem hpx hpy⟩
  smul_mem' := by
    rintro a x ⟨hx, hpx⟩
    change (∀ i : Fin 7, a • block x i ∈ binDual C) ∧
      (fun i : Fin 7 => cvqcPrivate1_parity (a • block x i)) ∈ checkSpace
    simp only [cvqcPrivate1_parity_smul]
    exact ⟨fun i => (binDual C).smul_mem a (hx i), checkSpace.smul_mem a hpx⟩

private def cvqcPrivate1_HasParityDescription {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ x, x ∈ C ↔ x ∈ binDual C ∧ cvqcPrivate1_parity x = 0

private lemma cvqcPrivate1_ones_mem_binDual {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : cvqcPrivate1_HasParityDescription C) : cvqcPrivate1_ones ∈ binDual C := by
  intro u hu
  rw [cvqcPrivate1_dot_ones_eq_parity]
  exact ((hC u).1 hu).2

private lemma cvqcPrivate1_dot_dual_eq {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : cvqcPrivate1_HasParityDescription C) (hOdd : cvqcPrivate1_parity (cvqcPrivate1_ones : Fin n → ZMod 2) = 1)
    {x y : Fin n → ZMod 2} (hx : x ∈ binDual C) (hy : y ∈ binDual C) :
    x ⬝ᵥ y = cvqcPrivate1_parity x * cvqcPrivate1_parity y := by
  have hOne := cvqcPrivate1_ones_mem_binDual hC
  have hPart : x - cvqcPrivate1_parity x • cvqcPrivate1_ones ∈ C := by
    apply (hC _).2
    refine ⟨(binDual C).sub_mem hx ((binDual C).smul_mem _ hOne), ?_⟩
    rw [sub_eq_add_neg, ← neg_smul, cvqcPrivate1_parity_add, cvqcPrivate1_parity_smul, hOdd, mul_one, add_neg_cancel]
  have hDot := hy _ hPart
  rwa [sub_dotProduct, smul_dotProduct, cvqcPrivate1_ones_dot_eq_parity, smul_eq_mul, sub_eq_zero] at hDot

private lemma cvqcPrivate1_mem_binDual_concatCheck_iff {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : cvqcPrivate1_HasParityDescription C)
    (hOdd : cvqcPrivate1_parity (cvqcPrivate1_ones : Fin n → ZMod 2) = 1) (x : Fin (7 * n) → ZMod 2) :
    x ∈ binDual (concatCheck C) ↔
      (∀ i : Fin 7, block x i ∈ binDual C) ∧ blockParity x ∈ binDual checkSpace := by
  have hOne := cvqcPrivate1_ones_mem_binDual hC
  constructor
  · intro hx
    have hInner (i : Fin 7) : block x i ∈ binDual C := by
      intro c hc
      let y := cvqcPrivate1_pack (Pi.single i c)
      have hBlock (j : Fin 7) : block y j = if j = i then c else 0 := by
        simp [y, Pi.single_apply]
      have hy : y ∈ concatCheck C := by
        change (∀ j, block y j ∈ binDual C) ∧ blockParity y ∈ checkSpace
        constructor
        · intro j
          rw [hBlock]
          split_ifs
          · exact ((hC c).1 hc).1
          · exact (binDual C).zero_mem
        · have hp : blockParity y = 0 := by
            ext j
            simp only [blockParity, hBlock, Pi.zero_apply]
            split_ifs
            · exact ((hC c).1 hc).2
            · exact cvqcPrivate1_parity_zero
          rw [hp]
          exact checkSpace.zero_mem
      have h := hx y hy
      rw [cvqcPrivate1_dot_blocks, Finset.sum_eq_single i] at h
      · simpa [hBlock] using h
      · intro j _ hji
        simp [hBlock, hji]
      · simp
    refine ⟨hInner, ?_⟩
    intro a ha
    let y := cvqcPrivate1_pack (fun i => a i • (cvqcPrivate1_ones : Fin n → ZMod 2))
    have hBlock (i : Fin 7) : block y i = a i • cvqcPrivate1_ones := cvqcPrivate1_block_pack _ _
    have hy : y ∈ concatCheck C := by
      change (∀ i, block y i ∈ binDual C) ∧ blockParity y ∈ checkSpace
      have hp : blockParity y = a := by
        ext i
        simp [blockParity, hBlock, cvqcPrivate1_parity_smul, hOdd]
      exact ⟨fun i => hBlock i ▸ (binDual C).smul_mem (a i) hOne, hp ▸ ha⟩
    have h := hx y hy
    rw [cvqcPrivate1_dot_blocks] at h
    simp_rw [hBlock, smul_dotProduct, cvqcPrivate1_ones_dot_eq_parity, smul_eq_mul] at h
    exact h
  · rintro ⟨hx, hpx⟩ y hy
    change (∀ i, block y i ∈ binDual C) ∧ blockParity y ∈ checkSpace at hy
    rw [cvqcPrivate1_dot_blocks]
    simp_rw [cvqcPrivate1_dot_dual_eq hC hOdd (hy.1 _) (hx _)]
    exact hpx (blockParity y) hy.2

private lemma cvqcPrivate1_concatCheck_parity {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : cvqcPrivate1_HasParityDescription C) (hOdd : cvqcPrivate1_parity (cvqcPrivate1_ones : Fin n → ZMod 2) = 1) :
    cvqcPrivate1_HasParityDescription (concatCheck C) := by
  intro x
  change ((∀ i, block x i ∈ binDual C) ∧ blockParity x ∈ checkSpace) ↔ _
  rw [mem_checkSpace_iff, cvqcPrivate1_mem_binDual_concatCheck_iff hC hOdd, cvqcPrivate1_parity_blocks]
  rw [show transversalWord ⬝ᵥ blockParity x = cvqcPrivate1_parity (blockParity x) from cvqcPrivate1_ones_dot_eq_parity _]
  exact and_assoc.symm

private lemma cvqcPrivate1_weight_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    binaryWeight x = ∑ i, binaryWeight (block x i) := by
  simp only [binaryWeight, Finset.card_filter]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 7 × Fin n ≃ _)
    (fun j : Fin (7 * n) => if x j ≠ 0 then 1 else 0), Fintype.sum_prod_type]
  rfl

private lemma cvqcPrivate1_weight_mul_eq_sum {ι : Type*} [Fintype ι] (x : ι → ZMod 2) (d : ℕ) :
    binaryWeight x * d = ∑ i, if x i ≠ 0 then d else 0 := by
  simp [Finset.sum_ite, binaryWeight]

private lemma cvqcPrivate1_binary_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private def cvqcPrivate1_LogicalWeight {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) : Prop :=
  IsLeast {w | ∃ x ∈ binDual C, x ∉ C ∧ binaryWeight x = w} d

private lemma cvqcPrivate1_concatCheck_weight {n d : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : cvqcPrivate1_HasParityDescription C) (hOdd : cvqcPrivate1_parity (cvqcPrivate1_ones : Fin n → ZMod 2) = 1)
    (hWeight : cvqcPrivate1_LogicalWeight C d) : cvqcPrivate1_LogicalWeight (concatCheck C) (3 * d) := by
  constructor
  · obtain ⟨z, hz, hzNot, hzWeight⟩ := hWeight.1
    have hzParity : cvqcPrivate1_parity z = 1 := by
      rcases cvqcPrivate1_binary_cases (cvqcPrivate1_parity z) with h | h
      · exact (hzNot ((hC z).2 ⟨hz, h⟩)).elim
      · exact h
    let x := cvqcPrivate1_pack (fun i => minimalLogicalWord i • z)
    have hxBlock (i : Fin 7) : block x i = minimalLogicalWord i • z := cvqcPrivate1_block_pack _ _
    have hxParity : blockParity x = minimalLogicalWord := by
      ext i
      simp [blockParity, hxBlock, cvqcPrivate1_parity_smul, hzParity]
    have hx : x ∈ binDual (concatCheck C) := by
      apply (cvqcPrivate1_mem_binDual_concatCheck_iff hC hOdd x).2
      exact ⟨fun i => hxBlock i ▸ (binDual C).smul_mem _ hz,
        hxParity ▸ minimalLogicalWord_mem_binDual⟩
    refine ⟨x, hx, ?_, ?_⟩
    · intro hxCheck
      change (∀ i, block x i ∈ binDual C) ∧ blockParity x ∈ checkSpace at hxCheck
      exact minimalLogicalWord_not_mem_checkSpace (hxParity ▸ hxCheck.2)
    · rw [cvqcPrivate1_weight_blocks]
      have hi (i : Fin 7) : binaryWeight (block x i) = if minimalLogicalWord i ≠ 0 then d else 0 := by
        rw [hxBlock i]
        rcases cvqcPrivate1_binary_cases (minimalLogicalWord i) with h | h
        · simp [h, binaryWeight]
        · simp [h, hzWeight]
      simp_rw [hi]
      rw [← cvqcPrivate1_weight_mul_eq_sum, binaryWeight_minimalLogicalWord]
  · rintro w ⟨x, hx, hxNot, rfl⟩
    have hxDual := (cvqcPrivate1_mem_binDual_concatCheck_iff hC hOdd x).1 hx
    have hxNotCheck : blockParity x ∉ checkSpace := fun h => hxNot ⟨hxDual.1, h⟩
    have hThree := logical_weight_ge_three hxDual.2 hxNotCheck
    have hi (i : Fin 7) : (if blockParity x i ≠ 0 then d else 0) ≤ binaryWeight (block x i) := by
      split_ifs with h
      · apply hWeight.2
        refine ⟨block x i, hxDual.1 i, ?_, rfl⟩
        exact fun hm => h (((hC _).1 hm).2)
      · exact Nat.zero_le _
    calc
      3 * d ≤ binaryWeight (blockParity x) * d := Nat.mul_le_mul_right d hThree
      _ = ∑ i, if blockParity x i ≠ 0 then d else 0 := cvqcPrivate1_weight_mul_eq_sum _ _
      _ ≤ ∑ i, binaryWeight (block x i) := Finset.sum_le_sum fun i _ => hi i
      _ = binaryWeight x := (cvqcPrivate1_weight_blocks x).symm

/-- At depth zero the single wire has no checks; each successive step concatenates
seven copies of the inner code using the seven-qubit Steane check space. -/
def checks : (v : ℕ) → Submodule (ZMod 2) (Fin (7 ^ v) → ZMod 2)
  | 0 => ⊥
  | v + 1 => (pow_succ' 7 v).symm ▸ concatCheck (checks v)

private lemma cvqcPrivate1_parity_ones_pow (v : ℕ) : cvqcPrivate1_parity (cvqcPrivate1_ones : Fin (7 ^ v) → ZMod 2) = 1 := by
  simp [cvqcPrivate1_parity, cvqcPrivate1_ones, Nat.cast_pow, show (7 : ZMod 2) = 1 by decide]

private lemma cvqcPrivate1_checks_parity_zero : cvqcPrivate1_HasParityDescription (checks 0) := by
  intro x
  let bottom : Submodule (ZMod 2) (Fin 1 → ZMod 2) := ⊥
  change x ∈ bottom ↔ x ∈ binDual bottom ∧ cvqcPrivate1_parity x = 0
  have hx : x ∈ binDual bottom := by
    intro w hw
    have hw0 : w = 0 := (Submodule.mem_bot (ZMod 2)).1 hw
    simp [hw0]
  have hp : cvqcPrivate1_parity x = x 0 := Fin.sum_univ_one _
  rw [hp, and_iff_right hx]
  exact ⟨fun h => congrFun ((Submodule.mem_bot (ZMod 2)).1 h) 0,
    fun h => (Submodule.mem_bot (ZMod 2)).2 (funext fun i => by simpa [Fin.eq_zero i] using h)⟩

private lemma cvqcPrivate1_parity_cast {n n' : ℕ} (h : n = n') (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    cvqcPrivate1_HasParityDescription (h ▸ C) ↔ cvqcPrivate1_HasParityDescription C := by
  subst n'
  rfl

private lemma cvqcPrivate1_checks_parity (v : ℕ) : cvqcPrivate1_HasParityDescription (checks v) := by
  induction v with
  | zero => exact cvqcPrivate1_checks_parity_zero
  | succ v ih =>
    rw [checks, cvqcPrivate1_parity_cast]
    exact cvqcPrivate1_concatCheck_parity ih (cvqcPrivate1_parity_ones_pow v)

/-- The check space at every depth is the even-parity part of its binary dual. -/
lemma mem_checks_iff (v : ℕ) (x : Fin (7 ^ v) → ZMod 2) :
    x ∈ checks v ↔ x ∈ binDual (checks v) ∧ (∑ i, x i) = 0 :=
  cvqcPrivate1_checks_parity v x

/-- The same self-orthogonal check space can be used for both Pauli types. -/
lemma checks_le_binDual (v : ℕ) : checks v ≤ binDual (checks v) :=
  fun _ hx => ((mem_checks_iff v _).1 hx).1

/-- The all-ones word is a representative of the nontrivial logical coset. -/
lemma allOnes_is_logical (v : ℕ) :
    (fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ∈ binDual (checks v) ∧
      (fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ∉ checks v := by
  constructor
  · intro w hw
    rw [show w ⬝ᵥ (fun _ => (1 : ZMod 2)) = cvqcPrivate1_parity w from cvqcPrivate1_dot_ones_eq_parity w]
    exact ((mem_checks_iff v w).1 hw).2
  · intro h
    have he : cvqcPrivate1_parity (cvqcPrivate1_ones : Fin (7 ^ v) → ZMod 2) = 0 := ((mem_checks_iff v _).1 h).2
    rw [cvqcPrivate1_parity_ones_pow] at he
    exact one_ne_zero he

/-- The recursive syndrome test reduces to the inner tests and the base test on their parities. -/
lemma mem_binDual_checks_next_iff (v : ℕ) (x : Fin (7 * 7 ^ v) → ZMod 2) :
    x ∈ binDual (concatCheck (checks v)) ↔
      (∀ i : Fin 7, block x i ∈ binDual (checks v)) ∧ blockParity x ∈ binDual checkSpace :=
  cvqcPrivate1_mem_binDual_concatCheck_iff (cvqcPrivate1_checks_parity v) (cvqcPrivate1_parity_ones_pow v) x

private lemma cvqcPrivate1_checks_weight_zero : cvqcPrivate1_LogicalWeight (checks 0) 1 := by
  change cvqcPrivate1_LogicalWeight (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) 1
  constructor
  · refine ⟨cvqcPrivate1_ones, ?_, ?_, ?_⟩
    · intro w hw
      simp [(Submodule.mem_bot (ZMod 2)).1 hw]
    · intro h
      have h0 := congrFun ((Submodule.mem_bot (ZMod 2)).1 h) 0
      exact (one_ne_zero : (1 : ZMod 2) ≠ 0) h0
    · decide
  · rintro w ⟨x, _, hx, rfl⟩
    have hx₀ : x 0 ≠ 0 := by
      intro h
      apply hx
      exact (Submodule.mem_bot (ZMod 2)).2 (funext fun i => by simpa [Fin.eq_zero i] using h)
    simp [binaryWeight, Finset.card_filter, hx₀]

private lemma cvqcPrivate1_weight_cast {n n' : ℕ} (h : n = n')
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) :
    cvqcPrivate1_LogicalWeight (h ▸ C) d ↔ cvqcPrivate1_LogicalWeight C d := by
  subst n'
  rfl

/-- The minimum weight of a nontrivial logical binary word is exactly `3 ^ v`. -/
lemma logical_binary_distance (v : ℕ) :
    IsLeast {w | ∃ x ∈ binDual (checks v), x ∉ checks v ∧ binaryWeight x = w} (3 ^ v) := by
  change cvqcPrivate1_LogicalWeight (checks v) (3 ^ v)
  induction v with
  | zero => exact cvqcPrivate1_checks_weight_zero
  | succ v ih =>
    rw [checks, cvqcPrivate1_weight_cast, pow_succ']
    exact cvqcPrivate1_concatCheck_weight (cvqcPrivate1_checks_parity v) (cvqcPrivate1_parity_ones_pow v) ih

end QSampVerif.Steane

end

section
-- LeanCVQC source module Definitions.QSampVerif_CSSDistance


/-!
# Positive-sign CSS stabilizers and their distance

A self-orthogonal binary check space gives a stabilizer whose elements have
normal form `X^u Z^w`. A Pauli commutes with this group if both binary labels
are in the dual, and it belongs to the group up to phase if both labels are
checks. The minimum logical Pauli weight then equals the minimum weight of a
dual word outside the check space.
-/

set_option autoImplicit false

namespace QSampVerif.CSS

open QAlgorithms QAlgorithms.Stabilizer PauliBinary
open scoped Matrix

private abbrev cvqcPrivate2_BinaryWord (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate2_CheckSpace (n : ℕ) := Submodule (ZMod 2) (cvqcPrivate2_BinaryWord n)
private abbrev cvqcPrivate2_Operator (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ
private abbrev cvqcPrivate2_Unitary (n : ℕ) := Matrix.unitaryGroup (Qubits n) ℂ

private noncomputable def cvqcPrivate2_X {n : ℕ} (u : cvqcPrivate2_BinaryWord n) : cvqcPrivate2_Unitary n := toUnitary (xString u)
private noncomputable def cvqcPrivate2_Z {n : ℕ} (w : cvqcPrivate2_BinaryWord n) : cvqcPrivate2_Unitary n := toUnitary (zString w)

private lemma cvqcPrivate2_binary_matrix_ext {n : ℕ} {A B : cvqcPrivate2_Operator n}
    (h : ∀ y z : cvqcPrivate2_BinaryWord n, A (bitsOfZMod y) (bitsOfZMod z) = B (bitsOfZMod y) (bitsOfZMod z)) :
    A = B := by
  ext y z
  obtain ⟨a, rfl⟩ := (bitsEquiv n).surjective y
  obtain ⟨b, rfl⟩ := (bitsEquiv n).surjective z
  exact h a b

private lemma cvqcPrivate2_X_mul_X {n : ℕ} (u v : cvqcPrivate2_BinaryWord n) : cvqcPrivate2_X u * cvqcPrivate2_X v = cvqcPrivate2_X (u + v) := by
  apply Subtype.ext
  apply cvqcPrivate2_binary_matrix_ext
  intro y z
  change ((xString u).toMatrix * (xString v).toMatrix) _ _ = (xString (u + v)).toMatrix _ _
  simp [mul_entry, matrix_entry, add_assoc, add_comm u v]

private lemma cvqcPrivate2_Z_mul_Z {n : ℕ} (u v : cvqcPrivate2_BinaryWord n) : cvqcPrivate2_Z u * cvqcPrivate2_Z v = cvqcPrivate2_Z (u + v) := by
  apply Subtype.ext
  apply cvqcPrivate2_binary_matrix_ext
  intro y z
  change ((zString u).toMatrix * (zString v).toMatrix) _ _ = (zString (u + v)).toMatrix _ _
  simp [mul_entry, matrix_entry]

@[simp] private lemma cvqcPrivate2_X_zero {n : ℕ} : cvqcPrivate2_X (0 : cvqcPrivate2_BinaryWord n) = 1 := by
  have h := cvqcPrivate2_X_mul_X (0 : cvqcPrivate2_BinaryWord n) 0
  simp only [zero_add] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

@[simp] private lemma cvqcPrivate2_Z_zero {n : ℕ} : cvqcPrivate2_Z (0 : cvqcPrivate2_BinaryWord n) = 1 := by
  have h := cvqcPrivate2_Z_mul_Z (0 : cvqcPrivate2_BinaryWord n) 0
  simp only [zero_add] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

private lemma cvqcPrivate2_X_Z_commute {n : ℕ} {u w : cvqcPrivate2_BinaryWord n} (h : w ⬝ᵥ u = 0) :
    cvqcPrivate2_X u * cvqcPrivate2_Z w = cvqcPrivate2_Z w * cvqcPrivate2_X u := by
  apply Subtype.ext
  exact (commute_zString_iff (xString u) w).2 (by simpa using h)

private lemma cvqcPrivate2_word_double {n : ℕ} (w : cvqcPrivate2_BinaryWord n) : w + w = 0 := by
  have hb : ∀ b : ZMod 2, b + b = 0 := by decide
  exact funext fun i => hb (w i)

private lemma cvqcPrivate2_mul_XZ {n : ℕ} (C : cvqcPrivate2_CheckSpace n) (hC : C ≤ binDual C)
    {u w u' w' : cvqcPrivate2_BinaryWord n} (hw : w ∈ C) (hu' : u' ∈ C) :
    (cvqcPrivate2_X u * cvqcPrivate2_Z w) * (cvqcPrivate2_X u' * cvqcPrivate2_Z w') = cvqcPrivate2_X (u + u') * cvqcPrivate2_Z (w + w') := by
  have h : w ⬝ᵥ u' = 0 := hC hu' w hw
  calc
    (cvqcPrivate2_X u * cvqcPrivate2_Z w) * (cvqcPrivate2_X u' * cvqcPrivate2_Z w') = cvqcPrivate2_X u * (cvqcPrivate2_Z w * cvqcPrivate2_X u') * cvqcPrivate2_Z w' := by simp [mul_assoc]
    _ = cvqcPrivate2_X u * (cvqcPrivate2_X u' * cvqcPrivate2_Z w) * cvqcPrivate2_Z w' := by rw [← cvqcPrivate2_X_Z_commute h]
    _ = (cvqcPrivate2_X u * cvqcPrivate2_X u') * (cvqcPrivate2_Z w * cvqcPrivate2_Z w') := by simp [mul_assoc]
    _ = cvqcPrivate2_X (u + u') * cvqcPrivate2_Z (w + w') := by rw [cvqcPrivate2_X_mul_X, cvqcPrivate2_Z_mul_Z]

private def cvqcPrivate2_cssWordSubgroup {n : ℕ} (C : cvqcPrivate2_CheckSpace n) (hC : C ≤ binDual C) :
    Subgroup (cvqcPrivate2_Unitary n) where
  carrier := {U | ∃ u ∈ C, ∃ w ∈ C, U = cvqcPrivate2_X u * cvqcPrivate2_Z w}
  one_mem' := by
    exact ⟨0, C.zero_mem, 0, C.zero_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, w, hw, rfl⟩ ⟨u', hu', w', hw', rfl⟩
    exact ⟨u + u', C.add_mem hu hu', w + w', C.add_mem hw hw', cvqcPrivate2_mul_XZ C hC hw hu'⟩
  inv_mem' := by
    rintro _ ⟨u, hu, w, hw, rfl⟩
    refine ⟨u, hu, w, hw, inv_eq_of_mul_eq_one_right ?_⟩
    rw [cvqcPrivate2_mul_XZ C hC hw hu, cvqcPrivate2_word_double, cvqcPrivate2_word_double]
    simp

private lemma cvqcPrivate2_X_mem_css {n : ℕ} {C : cvqcPrivate2_CheckSpace n} {u : cvqcPrivate2_BinaryWord n} (hu : u ∈ C) :
    cvqcPrivate2_X u ∈ cssGroup C C := Subgroup.subset_closure (Or.inl ⟨u, hu, rfl⟩)

private lemma cvqcPrivate2_Z_mem_css {n : ℕ} {C : cvqcPrivate2_CheckSpace n} {w : cvqcPrivate2_BinaryWord n} (hw : w ∈ C) :
    cvqcPrivate2_Z w ∈ cssGroup C C := Subgroup.subset_closure (Or.inr ⟨w, hw, rfl⟩)

private lemma cvqcPrivate2_css_eq_wordSubgroup {n : ℕ} (C : cvqcPrivate2_CheckSpace n) (hC : C ≤ binDual C) :
    cssGroup C C = cvqcPrivate2_cssWordSubgroup C hC := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).2
    intro U hU
    rcases hU with ⟨u, hu, hU⟩ | ⟨w, hw, hU⟩
    · have he : U = cvqcPrivate2_X u := Subtype.ext hU
      exact ⟨u, hu, 0, C.zero_mem, by simpa using he⟩
    · have he : U = cvqcPrivate2_Z w := Subtype.ext hU
      exact ⟨0, C.zero_mem, w, hw, by simpa using he⟩
  · rintro _ ⟨u, hu, w, hw, rfl⟩
    exact (cssGroup C C).mul_mem (cvqcPrivate2_X_mem_css hu) (cvqcPrivate2_Z_mem_css hw)

private lemma cvqcPrivate2_xz_entry {n : ℕ} (u w y z : cvqcPrivate2_BinaryWord n) :
    ((cvqcPrivate2_X u * cvqcPrivate2_Z w : cvqcPrivate2_Unitary n) : cvqcPrivate2_Operator n) (bitsOfZMod y) (bitsOfZMod z) =
      if y = z + u then sign (w ⬝ᵥ z) else 0 := by
  change ((xString u).toMatrix * (zString w).toMatrix) _ _ = _
  simp [mul_entry]

/-- Identical self-orthogonal binary check spaces give a positive-sign CSS stabilizer group. -/
lemma isStabilizerGroup {n : ℕ} (C : cvqcPrivate2_CheckSpace n) (hC : C ≤ binDual C) :
    IsStabilizerGroup (cssGroup C C) := by
  rw [cvqcPrivate2_css_eq_wordSubgroup C hC]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, w, hw, rfl⟩
    exact (pauliGroup n).mul_mem (toUnitary_mem_pauliGroup _) (toUnitary_mem_pauliGroup _)
  · rintro _ ⟨u, hu, w, hw, rfl⟩ _ ⟨u', hu', w', hw', rfl⟩
    rw [cvqcPrivate2_mul_XZ C hC hw hu', cvqcPrivate2_mul_XZ C hC hw' hu, add_comm u' u, add_comm w' w]
  · rintro _ ⟨u, hu, w, hw, rfl⟩ hNeg
    have h := congrArg (fun M : cvqcPrivate2_Operator n => M (bitsOfZMod (0 : cvqcPrivate2_BinaryWord n))
      (bitsOfZMod (0 : cvqcPrivate2_BinaryWord n))) hNeg
    simp only [cvqcPrivate2_xz_entry, zero_add, dotProduct_zero, sign_zero, Matrix.neg_apply, Matrix.one_apply,
      if_true] at h
    split_ifs at h <;> norm_num at h

/-- A Pauli commutes with both sets of CSS checks exactly when both binary words lie in the dual. -/
lemma mem_css_centralizer_iff {n : ℕ} (C : cvqcPrivate2_CheckSpace n) (hC : C ≤ binDual C) (P : PauliString n) :
    toUnitary P ∈ pauliCentralizer (cssGroup C C) ↔ xWord P ∈ binDual C ∧ zWord P ∈ binDual C := by
  constructor
  · intro h
    have hc : toUnitary P ∈ Subgroup.centralizer (cssGroup C C : Set (cvqcPrivate2_Unitary n)) := h.2
    refine ⟨?_, ?_⟩
    · intro w hw
      have hZ := (Subgroup.mem_centralizer_iff.1 hc) (cvqcPrivate2_Z w) (cvqcPrivate2_Z_mem_css hw)
      exact (commute_zString_iff P w).1 (congrArg Subtype.val hZ.symm)
    · intro u hu
      have hX := (Subgroup.mem_centralizer_iff.1 hc) (cvqcPrivate2_X u) (cvqcPrivate2_X_mem_css hu)
      exact (dotProduct_comm _ _).trans ((commute_xString_iff P u).1 (congrArg Subtype.val hX.symm))
  · rintro ⟨hx, hz⟩
    refine ⟨toUnitary_mem_pauliGroup P, Subgroup.mem_centralizer_iff.2 ?_⟩
    intro U hU
    change U ∈ cssGroup C C at hU
    rw [cvqcPrivate2_css_eq_wordSubgroup C hC] at hU
    obtain ⟨u, hu, w, hw, rfl⟩ := hU
    have hX : cvqcPrivate2_X u * toUnitary P = toUnitary P * cvqcPrivate2_X u := by
      apply Subtype.ext
      exact ((commute_xString_iff P u).2 ((dotProduct_comm _ _).trans (hz u hu))).symm
    have hZ : cvqcPrivate2_Z w * toUnitary P = toUnitary P * cvqcPrivate2_Z w := by
      apply Subtype.ext
      exact ((commute_zString_iff P w).2 (hx w hw)).symm
    calc
      (cvqcPrivate2_X u * cvqcPrivate2_Z w) * toUnitary P = cvqcPrivate2_X u * (cvqcPrivate2_Z w * toUnitary P) := mul_assoc ..
      _ = cvqcPrivate2_X u * (toUnitary P * cvqcPrivate2_Z w) := by rw [hZ]
      _ = (cvqcPrivate2_X u * toUnitary P) * cvqcPrivate2_Z w := (mul_assoc ..).symm
      _ = toUnitary P * (cvqcPrivate2_X u * cvqcPrivate2_Z w) := by rw [hX, mul_assoc]

private lemma cvqcPrivate2_scalar_is_phase {n : ℕ} (P : PauliString n) :
    ∃ c : ZMod 4, scalar P = Complex.I ^ c.val := by
  let exponents (i : Fin n) : ℕ := if P.ops i = .Y then 1 else 0
  let k := P.phase.val + ∑ i, exponents i
  refine ⟨(k : ZMod 4), ?_⟩
  have h0 : P.toMatrix (bitsOfZMod (xWord P)) (bitsOfZMod 0) = scalar P := by
    simp [matrix_entry]
  rw [← h0]
  have hLocal (p : Pauli) : p.mat (decide (xBit p = 1)) false =
      Complex.I ^ (if p = .Y then (1 : ℕ) else 0) := by
    cases p <;> simp [xBit, Pauli.mat, pauliX, pauliY, pauliZ, Matrix.one_apply]
  change Complex.I ^ P.phase.val * ∏ i, (P.ops i).mat (decide (xBit (P.ops i) = 1)) false = _
  simp_rw [hLocal]
  rw [show (∏ i, Complex.I ^ (if P.ops i = .Y then (1 : ℕ) else 0)) =
    Complex.I ^ ∑ i, exponents i from Finset.prod_pow_eq_pow_sum _ _ _, ← pow_add]
  exact (Complex.I_pow_eq_pow_mod k).trans (by rw [ZMod.val_natCast])

private lemma cvqcPrivate2_matrix_eq_scalar_XZ {n : ℕ} (P : PauliString n) :
    P.toMatrix = scalar P • ((cvqcPrivate2_X (xWord P) * cvqcPrivate2_Z (zWord P) : cvqcPrivate2_Unitary n) : cvqcPrivate2_Operator n) := by
  apply cvqcPrivate2_binary_matrix_ext
  intro y z
  simp only [matrix_entry, Matrix.smul_apply, smul_eq_mul, cvqcPrivate2_xz_entry]
  split_ifs <;> simp

private def cvqcPrivate2_binaryPauli {n : ℕ} (u w : cvqcPrivate2_BinaryWord n) : PauliString n :=
  ⟨0, fun i => pauliOfBits (decide (u i = 1)) (decide (w i = 1))⟩

private lemma cvqcPrivate2_binaryPauli_words {n : ℕ} (u w : cvqcPrivate2_BinaryWord n) :
    xWord (cvqcPrivate2_binaryPauli u w) = u ∧ zWord (cvqcPrivate2_binaryPauli u w) = w := by
  have bits (b : ZMod 2) : b = 0 ∨ b = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) b
  constructor <;> funext i <;> rcases bits (u i) with h | h <;> rcases bits (w i) with h' | h' <;>
    simp [xWord, zWord, cvqcPrivate2_binaryPauli, pauliOfBits, xBit, zBit, h, h']

/-- A CSS stabilizer contains a Pauli up to phase exactly when both binary words are checks. -/
lemma mem_css_phaseMultiples_iff {n : ℕ} (C : cvqcPrivate2_CheckSpace n) (hC : C ≤ binDual C) (P : PauliString n) :
    toUnitary P ∈ phaseMultiples (cssGroup C C) ↔ xWord P ∈ C ∧ zWord P ∈ C := by
  constructor
  · rintro ⟨c, U, hU, h⟩
    rw [cvqcPrivate2_css_eq_wordSubgroup C hC] at hU
    obtain ⟨u, hu, w, hw, rfl⟩ := hU
    let Q := cvqcPrivate2_binaryPauli u w
    obtain ⟨hx, hz⟩ := cvqcPrivate2_binaryPauli_words u w
    have hMulti : P.toMatrix = (Complex.I ^ c.val * (scalar Q)⁻¹) • Q.toMatrix := by
      change P.toMatrix = Complex.I ^ c.val • ((cvqcPrivate2_X u * cvqcPrivate2_Z w : cvqcPrivate2_Unitary n) : cvqcPrivate2_Operator n) at h
      rw [h, cvqcPrivate2_matrix_eq_scalar_XZ Q, show xWord Q = u from hx, show zWord Q = w from hz,
        smul_smul, mul_assoc, inv_mul_cancel₀ (scalar_ne_zero Q), mul_one]
    obtain ⟨hxu, hzw⟩ := words_eq_of_phase_multiple hMulti
    exact ⟨(hxu.trans hx).symm ▸ hu, (hzw.trans hz).symm ▸ hw⟩
  · rintro ⟨hx, hz⟩
    obtain ⟨c, hc⟩ := cvqcPrivate2_scalar_is_phase P
    exact ⟨c, cvqcPrivate2_X (xWord P) * cvqcPrivate2_Z (zWord P), (cssGroup C C).mul_mem (cvqcPrivate2_X_mem_css hx) (cvqcPrivate2_Z_mem_css hz),
      (cvqcPrivate2_matrix_eq_scalar_XZ P).trans (by rw [hc])⟩

private lemma cvqcPrivate2_binaryWeight_le_pauli {n : ℕ} (P : PauliString n) :
    Steane.binaryWeight (xWord P) ≤ P.weight ∧ Steane.binaryWeight (zWord P) ≤ P.weight := by
  rw [weight_eq_binary_support]
  constructor <;> apply Finset.card_le_card <;> intro i hi
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, Or.inl hi.2⟩
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, Or.inr hi.2⟩

/-- The Pauli distance is the minimum weight of a binary dual word outside the checks. -/
lemma isLeast_cssDistance {n d : ℕ} (C : cvqcPrivate2_CheckSpace n) (hC : C ≤ binDual C)
    (hd : IsLeast {w | ∃ x ∈ binDual C, x ∉ C ∧ Steane.binaryWeight x = w} d) :
    IsLeast (codeDistanceSet (cssGroup C C)) d := by
  constructor
  · obtain ⟨x, hDual, hNot, hWeight⟩ := hd.1
    refine ⟨xString x, ⟨toUnitary (xString x), ?_, rfl⟩, ?_, ?_⟩
    · rw [mem_css_centralizer_iff C hC]
      simpa using hDual
    · intro U hU hEq
      have he : U = toUnitary (xString x) := Subtype.ext hEq
      rw [he, mem_css_phaseMultiples_iff C hC] at hU
      exact hNot (by simpa using hU.1)
    · rw [weight_eq_binary_support, xWord_xString, zWord_xString]
      simpa [Steane.binaryWeight] using hWeight
  · rintro w ⟨P, ⟨U, hU, hEq⟩, hNot, rfl⟩
    have he : U = toUnitary P := Subtype.ext hEq
    rw [he, mem_css_centralizer_iff C hC] at hU
    have hOutside : ¬(xWord P ∈ C ∧ zWord P ∈ C) := by
      intro h
      exact hNot (toUnitary P) ((mem_css_phaseMultiples_iff C hC P).2 h) rfl
    by_cases hx : xWord P ∈ C
    · have hz : zWord P ∉ C := fun h => hOutside ⟨hx, h⟩
      exact (hd.2 ⟨zWord P, hU.2, hz, rfl⟩).trans (cvqcPrivate2_binaryWeight_le_pauli P).2
    · exact (hd.2 ⟨xWord P, hU.1, hx, rfl⟩).trans (cvqcPrivate2_binaryWeight_le_pauli P).1

/-- The binary check spaces of concatenated Steane codes define stabilizer groups. -/
lemma steane_isStabilizerGroup (v : ℕ) :
    IsStabilizerGroup (cssGroup (Steane.checks v) (Steane.checks v)) :=
  isStabilizerGroup _ (Steane.checks_le_binDual v)

/-- The concatenated Steane CSS group has Pauli distance exactly `3 ^ v`. -/
lemma steane_distance (v : ℕ) :
    IsLeast (codeDistanceSet (cssGroup (Steane.checks v) (Steane.checks v))) (3 ^ v) :=
  isLeast_cssDistance _ (Steane.checks_le_binDual v) (Steane.logical_binary_distance v)

end QSampVerif.CSS

end

section
-- LeanCVQC source module Definitions.QSampVerif_CSSCodespace


/-!
# The concatenated Steane codespace

The CSS checks force amplitudes to vanish outside the binary dual and to be
constant on cosets of the check space. The two parity cosets give an
orthonormal logical basis. Bitwise X and Z and the coordinatewise controlled
NOT act on this basis by the corresponding logical gates.
-/

set_option autoImplicit false

namespace QSampVerif.CSS

open QAlgorithms QAlgorithms.Stabilizer PauliBinary Steane
open scoped Matrix ComplexConjugate

private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate3_Space (n : ℕ) := EuclideanSpace ℂ (Qubits n)
private abbrev cvqcPrivate3_Operator (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ
private abbrev cvqcPrivate3_Unitary (n : ℕ) := Matrix.unitaryGroup (Qubits n) ℂ

private lemma cvqcPrivate3_act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  simp [act, Matrix.mulVec_mulVec]

private lemma cvqcPrivate3_act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) ψ = ψ := by simp [act]

private lemma cvqcPrivate3_mem_stabilizedSpace_iff {n : ℕ} (S : Subgroup (cvqcPrivate3_Unitary n)) (ψ : cvqcPrivate3_Space n) :
    ψ ∈ stabilizedSpace S ↔ ∀ U ∈ S, act (U : cvqcPrivate3_Operator n) ψ = ψ := by
  simp only [stabilizedSpace, Submodule.mem_iInf, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
    sub_eq_zero]
  congr! 3
  exact cvqcPrivate3_act_one ψ

private def cvqcPrivate3_fixingGroup {n : ℕ} (ψ : cvqcPrivate3_Space n) : Subgroup (cvqcPrivate3_Unitary n) where
  carrier := {U | act (U : cvqcPrivate3_Operator n) ψ = ψ}
  one_mem' := cvqcPrivate3_act_one ψ
  mul_mem' := by
    intro A B hA hB
    change act ((A : cvqcPrivate3_Operator n) * (B : cvqcPrivate3_Operator n)) ψ = ψ
    rw [cvqcPrivate3_act_mul, hB, hA]
  inv_mem' := by
    intro A hA
    change act (A : cvqcPrivate3_Operator n) ψ = ψ at hA
    change act ((A⁻¹ : cvqcPrivate3_Unitary n) : cvqcPrivate3_Operator n) ψ = ψ
    calc
      act ((A⁻¹ : cvqcPrivate3_Unitary n) : cvqcPrivate3_Operator n) ψ =
          act ((A⁻¹ : cvqcPrivate3_Unitary n) : cvqcPrivate3_Operator n) (act (A : cvqcPrivate3_Operator n) ψ) := by rw [hA]
      _ = act (((A⁻¹ * A : cvqcPrivate3_Unitary n) : cvqcPrivate3_Operator n)) ψ := (cvqcPrivate3_act_mul _ _ _).symm
      _ = ψ := by rw [inv_mul_cancel]; exact cvqcPrivate3_act_one ψ

private lemma cvqcPrivate3_mem_css_space_iff {n : ℕ} (C : Submodule (ZMod 2) (cvqcPrivate3_Word n)) (ψ : cvqcPrivate3_Space n) :
    ψ ∈ stabilizedSpace (cssGroup C C) ↔
      (∀ u ∈ C, act (xString u).toMatrix ψ = ψ) ∧ (∀ w ∈ C, act (zString w).toMatrix ψ = ψ) := by
  rw [cvqcPrivate3_mem_stabilizedSpace_iff]
  constructor
  · intro h
    exact ⟨fun u hu => h (toUnitary (xString u)) (Subgroup.subset_closure (Or.inl ⟨u, hu, rfl⟩)),
      fun w hw => h (toUnitary (zString w)) (Subgroup.subset_closure (Or.inr ⟨w, hw, rfl⟩))⟩
  · intro h
    have hLe : cssGroup C C ≤ cvqcPrivate3_fixingGroup ψ := (Subgroup.closure_le _).2 (by
      rintro U (⟨u, hu, hU⟩ | ⟨w, hw, hU⟩) <;> change act (U : cvqcPrivate3_Operator n) ψ = ψ
      · rw [hU]; exact h.1 u hu
      · rw [hU]; exact h.2 w hw)
    exact fun U hU => hLe hU

private lemma cvqcPrivate3_state_ext_binary {n : ℕ} {ψ φ : cvqcPrivate3_Space n}
    (h : ∀ x : cvqcPrivate3_Word n, ψ.ofLp (bitsOfZMod x) = φ.ofLp (bitsOfZMod x)) : ψ = φ := by
  apply WithLp.ofLp_injective 2
  funext y
  obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective y
  exact h x

private lemma cvqcPrivate3_act_X_apply {n : ℕ} (u x : cvqcPrivate3_Word n) (ψ : cvqcPrivate3_Space n) :
    (act (xString u).toMatrix ψ).ofLp (bitsOfZMod x) = ψ.ofLp (bitsOfZMod (x + u)) := by
  simp [act_apply]

private lemma cvqcPrivate3_act_Z_apply {n : ℕ} (w x : cvqcPrivate3_Word n) (ψ : cvqcPrivate3_Space n) :
    (act (zString w).toMatrix ψ).ofLp (bitsOfZMod x) =
      sign (w ⬝ᵥ x) * ψ.ofLp (bitsOfZMod x) := by
  simp [act_apply]

/-- Stabilized amplitudes vanish outside the binary dual and are constant under check translations. -/
lemma mem_css_space_iff_amplitudes {n : ℕ} (C : Submodule (ZMod 2) (cvqcPrivate3_Word n)) (ψ : cvqcPrivate3_Space n) :
    ψ ∈ stabilizedSpace (cssGroup C C) ↔
      (∀ x : cvqcPrivate3_Word n, x ∉ binDual C → ψ.ofLp (bitsOfZMod x) = 0) ∧
      ∀ u ∈ C, ∀ x : cvqcPrivate3_Word n, ψ.ofLp (bitsOfZMod (x + u)) = ψ.ofLp (bitsOfZMod x) := by
  rw [cvqcPrivate3_mem_css_space_iff]
  constructor
  · rintro ⟨hX, hZ⟩
    refine ⟨?_, fun u hu x => ?_⟩
    · intro x hx
      change ¬∀ w ∈ C, w ⬝ᵥ x = 0 at hx
      push Not at hx
      obtain ⟨w, hw, hPair⟩ := hx
      have h := congrArg (fun φ : cvqcPrivate3_Space n => φ.ofLp (bitsOfZMod x)) (hZ w hw)
      rw [cvqcPrivate3_act_Z_apply, sign, if_neg hPair, neg_one_mul] at h
      linear_combination -h / 2
    · have h := congrArg (fun φ : cvqcPrivate3_Space n => φ.ofLp (bitsOfZMod x)) (hX u hu)
      rwa [cvqcPrivate3_act_X_apply] at h
  · rintro ⟨hSupport, hPeriod⟩
    refine ⟨fun u hu => cvqcPrivate3_state_ext_binary fun x => ?_, fun w hw => cvqcPrivate3_state_ext_binary fun x => ?_⟩
    · rw [cvqcPrivate3_act_X_apply, hPeriod u hu x]
    · rw [cvqcPrivate3_act_Z_apply]
      by_cases hx : x ∈ binDual C
      · rw [hx w hw, sign_zero, one_mul]
      · rw [hSupport x hx, mul_zero]

private def cvqcPrivate3_parity {n : ℕ} (x : cvqcPrivate3_Word n) : ZMod 2 := ∑ i, x i
/-- The binary parity of a computational-basis label. -/
def logicalParity {n : ℕ} (x : cvqcPrivate3_Word n) : Bool := decide (cvqcPrivate3_parity x = 1)

private lemma cvqcPrivate3_parity_add {n : ℕ} (x y : cvqcPrivate3_Word n) : cvqcPrivate3_parity (x + y) = cvqcPrivate3_parity x + cvqcPrivate3_parity y := by
  simp [cvqcPrivate3_parity, Finset.sum_add_distrib]

private lemma cvqcPrivate3_bit_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma cvqcPrivate3_logicalParity_eq {n : ℕ} {x y : cvqcPrivate3_Word n} : logicalParity x = logicalParity y ↔ cvqcPrivate3_parity x = cvqcPrivate3_parity y := by
  rcases cvqcPrivate3_bit_cases (cvqcPrivate3_parity x) with hx | hx <;> rcases cvqcPrivate3_bit_cases (cvqcPrivate3_parity y) with hy | hy <;>
    simp [logicalParity, hx, hy]

private lemma cvqcPrivate3_logicalParity_add {n : ℕ} (x y : cvqcPrivate3_Word n) :
    logicalParity (x + y) = xor (logicalParity x) (logicalParity y) := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases cvqcPrivate3_bit_cases (cvqcPrivate3_parity x) with hx | hx <;> rcases cvqcPrivate3_bit_cases (cvqcPrivate3_parity y) with hy | hy <;>
    simp [logicalParity, cvqcPrivate3_parity_add, hx, hy, h]

private lemma cvqcPrivate3_parity_checks {v : ℕ} {u : cvqcPrivate3_Word (7 ^ v)} (hu : u ∈ checks v) : cvqcPrivate3_parity u = 0 :=
  ((mem_checks_iff v u).1 hu).2

private def cvqcPrivate3_logicalRep (v : ℕ) (b : Bool) : cvqcPrivate3_Word (7 ^ v) := if b then fun _ => 1 else 0

private lemma cvqcPrivate3_logicalRep_mem_dual (v : ℕ) (b : Bool) : cvqcPrivate3_logicalRep v b ∈ binDual (checks v) := by
  cases b
  · exact (binDual (checks v)).zero_mem
  · exact (allOnes_is_logical v).1

private lemma cvqcPrivate3_parity_logicalRep (v : ℕ) (b : Bool) : cvqcPrivate3_parity (cvqcPrivate3_logicalRep v b) = if b then 1 else 0 := by
  cases b <;> simp [cvqcPrivate3_parity, cvqcPrivate3_logicalRep, Nat.cast_pow, show (7 : ZMod 2) = 1 by decide]

private lemma cvqcPrivate3_logicalParity_logicalRep (v : ℕ) (b : Bool) : logicalParity (cvqcPrivate3_logicalRep v b) = b := by
  cases b <;> simp [logicalParity, cvqcPrivate3_parity_logicalRep]

private lemma cvqcPrivate3_check_translation {v : ℕ} {x y : cvqcPrivate3_Word (7 ^ v)}
    (hx : x ∈ binDual (checks v)) (hy : y ∈ binDual (checks v)) (hp : logicalParity x = logicalParity y) :
    x - y ∈ checks v := by
  apply (mem_checks_iff v _).2
  refine ⟨(binDual (checks v)).sub_mem hx hy, ?_⟩
  change cvqcPrivate3_parity (x - y) = 0
  rw [sub_eq_add_neg, cvqcPrivate3_parity_add]
  have hneg : cvqcPrivate3_parity (-y) = -cvqcPrivate3_parity y := by simp [cvqcPrivate3_parity]
  rw [hneg, (cvqcPrivate3_logicalParity_eq.1 hp), add_neg_cancel]

private noncomputable def cvqcPrivate3_coefficientMap (v : ℕ) : (Bool → ℂ) →ₗ[ℂ] cvqcPrivate3_Space (7 ^ v) where
  toFun f := open Classical in WithLp.toLp 2 fun q =>
    let x := (bitsEquiv (7 ^ v)).symm q
    if x ∈ binDual (checks v) then f (logicalParity x) else 0
  map_add' f g := by
    apply WithLp.ofLp_injective 2
    funext x
    classical
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' a f := by
    apply WithLp.ofLp_injective 2
    funext x
    classical
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private lemma cvqcPrivate3_coefficientMap_apply (v : ℕ) (f : Bool → ℂ) (x : cvqcPrivate3_Word (7 ^ v)) :
    (cvqcPrivate3_coefficientMap v f).ofLp (bitsOfZMod x) =
      open Classical in if x ∈ binDual (checks v) then f (logicalParity x) else 0 := by
  classical
  change (if (bitsEquiv (7 ^ v)).symm (bitsEquiv (7 ^ v) x) ∈ binDual (checks v) then
    f (logicalParity ((bitsEquiv (7 ^ v)).symm (bitsEquiv (7 ^ v) x))) else 0) = _
  simp only [Equiv.symm_apply_apply]

private lemma cvqcPrivate3_coefficientMap_injective (v : ℕ) : Function.Injective (cvqcPrivate3_coefficientMap v) := by
  intro f g h
  funext b
  have hb := congrArg (fun ψ : cvqcPrivate3_Space (7 ^ v) => ψ.ofLp (bitsOfZMod (cvqcPrivate3_logicalRep v b))) h
  simpa [cvqcPrivate3_coefficientMap_apply, cvqcPrivate3_logicalRep_mem_dual, cvqcPrivate3_logicalParity_logicalRep] using hb

private lemma cvqcPrivate3_coefficientMap_range (v : ℕ) :
    LinearMap.range (cvqcPrivate3_coefficientMap v) = stabilizedSpace (cssGroup (checks v) (checks v)) := by
  ext ψ
  rw [mem_css_space_iff_amplitudes]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun x hx => by rw [cvqcPrivate3_coefficientMap_apply, if_neg hx], fun u hu x => ?_⟩
    have huD := checks_le_binDual v hu
    have hDual : x + u ∈ binDual (checks v) ↔ x ∈ binDual (checks v) :=
      (binDual (checks v)).add_mem_iff_left huD
    have hp : logicalParity (x + u) = logicalParity x := by
      apply cvqcPrivate3_logicalParity_eq.2
      rw [cvqcPrivate3_parity_add, cvqcPrivate3_parity_checks hu, add_zero]
    rw [cvqcPrivate3_coefficientMap_apply, cvqcPrivate3_coefficientMap_apply]
    by_cases hx : x ∈ binDual (checks v)
    · rw [if_pos hx, if_pos (hDual.2 hx), hp]
    · rw [if_neg hx, if_neg (fun h => hx (hDual.1 h))]
  · rintro ⟨hSupport, hPeriod⟩
    let f : Bool → ℂ := fun b => ψ.ofLp (bitsOfZMod (cvqcPrivate3_logicalRep v b))
    refine ⟨f, cvqcPrivate3_state_ext_binary fun x => ?_⟩
    rw [cvqcPrivate3_coefficientMap_apply]
    by_cases hx : x ∈ binDual (checks v)
    · let y := cvqcPrivate3_logicalRep v (logicalParity x)
      have hy : y ∈ binDual (checks v) := cvqcPrivate3_logicalRep_mem_dual _ _
      have hp : logicalParity x = logicalParity y := (cvqcPrivate3_logicalParity_logicalRep _ _).symm
      have hu := cvqcPrivate3_check_translation hx hy hp
      have hxy := hPeriod (x - y) hu y
      rw [add_comm, sub_add_cancel] at hxy
      exact (if_pos hx).trans hxy.symm
    · exact (if_neg hx).trans (hSupport x hx).symm

/-- The concatenated Steane codespace has one independent amplitude per parity class. -/
lemma steane_codespace_dimension (v : ℕ) :
    Module.finrank ℂ (stabilizedSpace (cssGroup (checks v) (checks v))) = 2 ^ 1 := by
  rw [← cvqcPrivate3_coefficientMap_range, LinearMap.finrank_range_of_inj (cvqcPrivate3_coefficientMap_injective v)]
  norm_num

private noncomputable def cvqcPrivate3_checkSupport (v : ℕ) : Finset (cvqcPrivate3_Word (7 ^ v)) :=
  open Classical in Finset.univ.filter fun x => x ∈ checks v

private noncomputable def cvqcPrivate3_cosetSupport (v : ℕ) (b : Bool) : Finset (cvqcPrivate3_Word (7 ^ v)) :=
  open Classical in Finset.univ.filter fun x => x ∈ binDual (checks v) ∧ logicalParity x = b

private lemma cvqcPrivate3_cosetSupport_card (v : ℕ) (b : Bool) :
    (cvqcPrivate3_cosetSupport v b).card = (cvqcPrivate3_checkSupport v).card := by
  let r := cvqcPrivate3_logicalRep v b
  symm
  apply Finset.card_equiv (Equiv.addRight r)
  intro x
  change x ∈ cvqcPrivate3_checkSupport v ↔ x + r ∈ cvqcPrivate3_cosetSupport v b
  simp only [cvqcPrivate3_checkSupport, cvqcPrivate3_cosetSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_checks_iff v x, ← (binDual (checks v)).add_mem_iff_left (cvqcPrivate3_logicalRep_mem_dual v b)]
  change (_ ∧ cvqcPrivate3_parity x = 0) ↔ _
  have hp : logicalParity (x + r) = b ↔ cvqcPrivate3_parity x = 0 := by
    calc
      _ ↔ logicalParity (x + r) = logicalParity r := by rw [show logicalParity r = b from cvqcPrivate3_logicalParity_logicalRep v b]
      _ ↔ cvqcPrivate3_parity (x + r) = cvqcPrivate3_parity r := cvqcPrivate3_logicalParity_eq
      _ ↔ _ := by simp [cvqcPrivate3_parity_add]
  rw [hp]

private lemma cvqcPrivate3_checkSupport_card_pos (v : ℕ) : 0 < (cvqcPrivate3_checkSupport v).card := by
  apply Finset.card_pos.2
  refine ⟨0, ?_⟩
  simp [cvqcPrivate3_checkSupport]

/-- The common positive amplitude of the two normalized parity-coset states. -/
noncomputable def logicalNormalization (v : ℕ) : ℂ :=
  ((Real.sqrt ((cvqcPrivate3_checkSupport v).card : ℝ))⁻¹ : ℝ)

/-- The ideal normalized logical state has constant amplitude on its dual parity coset. -/
noncomputable def logicalState (v : ℕ) (b : Bool) : cvqcPrivate3_Space (7 ^ v) :=
  cvqcPrivate3_coefficientMap v fun p => if p = b then logicalNormalization v else 0

lemma logicalState_amplitude (v : ℕ) (b : Bool) (x : cvqcPrivate3_Word (7 ^ v)) :
    (logicalState v b).ofLp (bitsOfZMod x) = open Classical in
      if x ∈ binDual (checks v) ∧ logicalParity x = b then logicalNormalization v else 0 := by
  rw [logicalState, cvqcPrivate3_coefficientMap_apply]
  split_ifs <;> simp_all

lemma logicalState_mem (v : ℕ) (b : Bool) :
    logicalState v b ∈ stabilizedSpace (cssGroup (checks v) (checks v)) := by
  rw [← cvqcPrivate3_coefficientMap_range]
  exact LinearMap.mem_range_self _ _

/-- The two ideal logical states span the stabilized space. -/
lemma logicalStates_span (v : ℕ) :
    Submodule.span ℂ (Set.range (logicalState v)) = stabilizedSpace (cssGroup (checks v) (checks v)) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨b, rfl⟩
    exact logicalState_mem v b
  · intro ψ hψ
    rw [← cvqcPrivate3_coefficientMap_range] at hψ
    obtain ⟨f, rfl⟩ := hψ
    have hn : 0 < ((cvqcPrivate3_checkSupport v).card : ℝ) := by exact_mod_cast cvqcPrivate3_checkSupport_card_pos v
    have hNorm : logicalNormalization v ≠ 0 := by
      exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 hn))
    have h : cvqcPrivate3_coefficientMap v f = (f false / logicalNormalization v) • logicalState v false +
        (f true / logicalNormalization v) • logicalState v true := by
      rw [logicalState, logicalState, ← map_smul, ← map_smul, ← map_add]
      apply congrArg (cvqcPrivate3_coefficientMap v)
      funext b
      cases b <;> simp [div_mul_cancel₀ _ hNorm]
    rw [h]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨false, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨true, rfl⟩)

lemma logicalState_norm (v : ℕ) (b : Bool) : ‖logicalState v b‖ = 1 := by
  classical
  rw [EuclideanSpace.norm_eq, ← Equiv.sum_comp (bitsEquiv (7 ^ v))
    (fun q => ‖(logicalState v b).ofLp q‖ ^ 2)]
  simp only [bitsEquiv_apply]
  simp_rw [logicalState_amplitude, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero,
    zero_pow (show (2 : ℕ) ≠ 0 by decide)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  change √((cvqcPrivate3_cosetSupport v b).card * ‖logicalNormalization v‖ ^ 2) = 1
  rw [cvqcPrivate3_cosetSupport_card]
  have hn : 0 < ((cvqcPrivate3_checkSupport v).card : ℝ) := by exact_mod_cast cvqcPrivate3_checkSupport_card_pos v
  simp only [logicalNormalization, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hn.le]
  rw [mul_inv_cancel₀ hn.ne', Real.sqrt_one]

lemma logicalState_orthogonal (v : ℕ) :
    inner ℂ (logicalState v false) (logicalState v true) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply]
  rw [← Equiv.sum_comp (bitsEquiv (7 ^ v))
    (fun q => (logicalState v true).ofLp q * star ((logicalState v false).ofLp q))]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [bitsEquiv_apply, logicalState_amplitude]
  cases logicalParity x <;> simp

private lemma cvqcPrivate3_allPauli_X (n : ℕ) : allPauli n .X = (xString (fun _ => 1 : cvqcPrivate3_Word n)).toMatrix := by
  have h : xOps (fun _ => 1 : cvqcPrivate3_Word n) = fun _ => .X := by funext i; simp [xOps]
  simp [allPauli, pauliOps, xString, h]

private lemma cvqcPrivate3_allPauli_Z (n : ℕ) : allPauli n .Z = (zString (fun _ => 1 : cvqcPrivate3_Word n)).toMatrix := by
  have h : zOps (fun _ => 1 : cvqcPrivate3_Word n) = fun _ => .Z := by funext i; simp [zOps]
  simp [allPauli, pauliOps, zString, h]

/-- Bitwise X flips the logical parity coset. -/
lemma logicalState_X (v : ℕ) (b : Bool) :
    act (allPauli (7 ^ v) .X) (logicalState v b) = logicalState v (!b) := by
  classical
  apply cvqcPrivate3_state_ext_binary
  intro x
  rw [cvqcPrivate3_allPauli_X, cvqcPrivate3_act_X_apply, logicalState_amplitude, logicalState_amplitude]
  have hd : x + cvqcPrivate3_logicalRep v true ∈ binDual (checks v) ↔ x ∈ binDual (checks v) :=
    (binDual (checks v)).add_mem_iff_left (cvqcPrivate3_logicalRep_mem_dual v true)
  have hp : logicalParity (x + cvqcPrivate3_logicalRep v true) = !logicalParity x := by
    rw [cvqcPrivate3_logicalParity_add, cvqcPrivate3_logicalParity_logicalRep]
    cases logicalParity x <;> rfl
  change (if _ ∧ logicalParity (x + cvqcPrivate3_logicalRep v true) = b then _ else 0) = _
  have hb : logicalParity (x + cvqcPrivate3_logicalRep v true) = b ↔ logicalParity x = !b := by
    rw [hp]
    cases logicalParity x <;> cases b <;> decide
  exact if_congr (and_congr hd hb) rfl rfl

/-- Bitwise Z multiplies the logical state by the sign of its parity. -/
lemma logicalState_Z (v : ℕ) (b : Bool) :
    act (allPauli (7 ^ v) .Z) (logicalState v b) =
      (if b then (-1 : ℂ) else 1) • logicalState v b := by
  apply cvqcPrivate3_state_ext_binary
  intro x
  rw [cvqcPrivate3_allPauli_Z, cvqcPrivate3_act_Z_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, logicalState_amplitude]
  have hDot : (fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ⬝ᵥ x = cvqcPrivate3_parity x := by
    simp [dotProduct, cvqcPrivate3_parity]
  rw [hDot]
  by_cases hx : x ∈ binDual (checks v) ∧ logicalParity x = b
  · rw [if_pos hx]
    have hs : sign (cvqcPrivate3_parity x) = if b then (-1 : ℂ) else 1 := by
      rcases cvqcPrivate3_bit_cases (cvqcPrivate3_parity x) with hp | hp <;> cases b <;> simp_all [logicalParity]
    rw [hs]
  · simp [hx]

private lemma cvqcPrivate3_bitsOfZMod_add {n : ℕ} (x y : cvqcPrivate3_Word n) :
    bitsOfZMod (x + y) = fun i => xor (bitsOfZMod x i) (bitsOfZMod y i) := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  funext i
  rcases cvqcPrivate3_bit_cases (x i) with hx | hx <;> rcases cvqcPrivate3_bit_cases (y i) with hy | hy <;>
    simp [bitsOfZMod, hx, hy, h]

private lemma cvqcPrivate3_word_double {n : ℕ} (x : cvqcPrivate3_Word n) : x + x = 0 := by
  have hb : ∀ a : ZMod 2, a + a = 0 := by decide
  exact funext fun i => hb (x i)

private lemma cvqcPrivate3_act_transversalCNOT_apply {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n × Qubits n))
    (x y : cvqcPrivate3_Word n) :
    (act (transversalCNOT n) ψ).ofLp (bitsOfZMod x, bitsOfZMod y) =
      ψ.ofLp (bitsOfZMod x, bitsOfZMod (y + x)) := by
  change (∑ p : Qubits n × Qubits n,
    transversalCNOT n (bitsOfZMod x, bitsOfZMod y) p * ψ.ofLp p) = _
  rw [Finset.sum_eq_single (bitsOfZMod x, bitsOfZMod (y + x))]
  · have h : y + x + x = y := by rw [add_assoc, cvqcPrivate3_word_double, add_zero]
    simp [transversalCNOT, ← cvqcPrivate3_bitsOfZMod_add, h]
  · rintro ⟨u, w⟩ _ hne
    obtain ⟨a, rfl⟩ := (bitsEquiv n).surjective u
    obtain ⟨b, rfl⟩ := (bitsEquiv n).surjective w
    simp only [bitsEquiv_apply, transversalCNOT, Matrix.of_apply, ← cvqcPrivate3_bitsOfZMod_add]
    split_ifs with h
    · have ha : x = a := (bitsEquiv n).injective h.1
      have hb : y = b + a := (bitsEquiv n).injective h.2
      have he : b = y + x := by rw [ha, hb, add_assoc, cvqcPrivate3_word_double, add_zero]
      exact (hne (by rw [← ha, he]; rfl)).elim
    · exact zero_mul _
  · simp

/-- Coordinatewise CNOT performs the logical CNOT on the ideal parity-coset states. -/
lemma logicalState_CNOT (v : ℕ) (a b : Bool) :
    act (transversalCNOT (7 ^ v)) (tensorVec (logicalState v a) (logicalState v b)) =
      tensorVec (logicalState v a) (logicalState v (xor a b)) := by
  classical
  apply WithLp.ofLp_injective 2
  funext p
  obtain ⟨u, w⟩ := p
  obtain ⟨x, rfl⟩ := (bitsEquiv (7 ^ v)).surjective u
  obtain ⟨y, rfl⟩ := (bitsEquiv (7 ^ v)).surjective w
  simp only [bitsEquiv_apply, cvqcPrivate3_act_transversalCNOT_apply]
  change (logicalState v a).ofLp (bitsOfZMod x) * (logicalState v b).ofLp (bitsOfZMod (y + x)) =
    (logicalState v a).ofLp (bitsOfZMod x) * (logicalState v (xor a b)).ofLp (bitsOfZMod y)
  by_cases hx : x ∈ binDual (checks v) ∧ logicalParity x = a
  · apply congrArg ((logicalState v a).ofLp (bitsOfZMod x) * ·)
    rw [logicalState_amplitude, logicalState_amplitude]
    have hd := (binDual (checks v)).add_mem_iff_left (x := y) hx.1
    have hp : logicalParity (y + x) = b ↔ logicalParity y = xor a b := by
      rw [cvqcPrivate3_logicalParity_add, hx.2]
      cases logicalParity y <;> cases a <;> cases b <;> decide
    exact if_congr (and_congr hd hp) rfl rfl
  · rw [logicalState_amplitude, if_neg hx, zero_mul, zero_mul]

end QSampVerif.CSS

end


