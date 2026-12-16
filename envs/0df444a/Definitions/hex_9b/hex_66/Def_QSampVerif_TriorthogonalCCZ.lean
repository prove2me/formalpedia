-- Prove2me | Definitions.hex_9b.hex_66.Def_QSampVerif_TriorthogonalCCZ
-- name    : QSampVerif_TriorthogonalCCZ
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T15:53:54.656483+00:00
-- url     : https://prove2.me/theorems/9b661527-d53d-5583-b378-9072ae946d93
-- title:
--   Binary encoding for transversal CCZ distillation
-- statement:
--   The code is defined by a $5\times14$ binary generator with two logical rows and three check rows. An encoded word is obtained by multiplying the generator by its logical and check coordinates. The module gives the parity of the coordinatewise product of three encoded words, which identifies the phase applied by transversal CCZ to the three encoded blocks.
--
--   These definitions and their basic identities implement the CCZ distillation block used in Section 10 of the paper.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalCCZ.lean

/-
Source adapted from https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalCCZ.lean.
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

import Definitions.hex_95.hex_24.Def_QSampVerif_PauliBinary
set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open scoped Matrix

/-- The two odd logical representatives followed by the three even X-check rows of
the `[[14,2,2]]` triorthogonal code in Section 10. -/
def generator : Matrix (Fin 5) (Fin 14) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1;
     1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1;
     0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1]

/-- The parity of the common support of three binary words. -/
def parity {n : ℕ} (x y z : Fin n → ZMod 2) : ZMod 2 :=
  ∑ j, x j * y j * z j

set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
/-- The only odd row-overlap values occur when the same odd logical row is used three times.
The entries with exactly two repeated rows also verify pairwise overlaps. -/
theorem row_parity :
    ∀ i j k : Fin 5, parity (generator i) (generator j) (generator k) =
      if i = j then if i = k then if i.val < 2 then 1 else 0 else 0 else 0 := by
  decide

/-- A codeword is a linear combination of the generator rows. -/
def encodeRows (v : Fin 5 → ZMod 2) : Fin 14 → ZMod 2 :=
  fun j => ∑ i, v i * generator i j

private theorem parity_encodeRows_expand (x y z : Fin 5 → ZMod 2) :
    parity (encodeRows x) (encodeRows y) (encodeRows z) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        (x i * y j * z k) * parity (generator i) (generator j) (generator k) := by
  unfold parity encodeRows
  calc
    _ = ∑ r : Fin 14, ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        (x i * generator i r) * (y j * generator j r) * (z k * generator k r) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring

/-- The three encoded words accumulate exactly the two logical CCZ exponents. -/
theorem parity_encodeRows (x y z : Fin 5 → ZMod 2) :
    parity (encodeRows x) (encodeRows y) (encodeRows z) =
      x 0 * y 0 * z 0 + x 1 * y 1 * z 1 := by
  rw [parity_encodeRows_expand]
  simp only [row_parity, mul_ite, mul_zero, mul_one]
  simp [Fin.sum_univ_five]

abbrev Logical := Fin 2 → ZMod 2
abbrev Check := Fin 3 → ZMod 2
abbrev Physical := Fin 14 → ZMod 2
abbrev Blocks (α : Type*) := α × α × α

/-- The computational-basis labels in the encoding of a logical basis state. -/
def codeword (x : Logical) (a : Check) : Physical :=
  encodeRows (Fin.addCases (motive := fun _ : Fin (2 + 3) => ZMod 2) x a)

/-- Tensor the three encodings with their separate X-check superpositions. -/
noncomputable def encodeThree {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : Blocks Physical) (r : Ref) : ℂ :=
  ∑ l : Blocks Logical, ∑ g : Blocks Check,
    if p = (codeword l.1 g.1, codeword l.2.1 g.2.1, codeword l.2.2 g.2.2) then
      (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3 * ψ l r else 0

theorem parity_codeword (l : Blocks Logical) (g : Blocks Check) :
    parity (codeword l.1 g.1) (codeword l.2.1 g.2.1) (codeword l.2.2 g.2.2) =
      parity l.1 l.2.1 l.2.2 := by
  simp only [codeword, parity_encodeRows]
  have h₀ (x : Logical) (a : Check) :
      Fin.addCases (motive := fun _ : Fin (2 + 3) => ZMod 2) x a 0 = x 0 :=
    @Fin.addCases_left 2 3 (fun _ => ZMod 2) x a (0 : Fin 2)
  have h₁ (x : Logical) (a : Check) :
      Fin.addCases (motive := fun _ : Fin (2 + 3) => ZMod 2) x a 1 = x 1 :=
    @Fin.addCases_left 2 3 (fun _ => ZMod 2) x a (1 : Fin 2)
  simp only [parity, Fin.sum_univ_two, h₀, h₁]

/-- Section 10's transversal CCZ acts on independently encoded logical triples.
The amplitude identity permits arbitrary entanglement between blocks and with a reference. -/
theorem transversal_ccz_encodeThree {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ)
    (p : Blocks Physical) (r : Ref) :
    PauliBinary.sign (parity p.1 p.2.1 p.2.2) * encodeThree ψ p r =
      encodeThree (fun l s => PauliBinary.sign (parity l.1 l.2.1 l.2.2) * ψ l s) p r := by
  simp only [encodeThree, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro g _
  split_ifs with h
  · rw [h, parity_codeword]
    ring
  · simp

end QSampVerif.TriorthogonalCCZ


