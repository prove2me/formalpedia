-- Prove2me | Definitions.hex_2b.hex_22.Def_CVQC_ExistingTheory_ebceed0806
-- name    : CVQC_ExistingTheory_ebceed0806
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T16:08:53.027689+00:00
-- url     : https://prove2.me/theorems/2b2269ae-e973-582f-99b3-ea7842618f83
-- title:
--   Clifford encoder for concatenated Steane codes
-- statement:
--   The base Steane encoder on seven wires uses Hadamards to sample three binary check coefficients coherently. Controlled-NOT gates expand those coefficients into the check-space word and add the logical input. The depth-$v$ encoder applies this base circuit across the designated wires of seven inner blocks, then encodes each inner block. The circuit layers obey the protocol’s disjoint-wire requirement.
--
--   This provides the encoding circuit used by the verified polynomial-time compiler.
--
--   Source modules: [QSampVerif_SteaneEncoder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_SteaneEncoder.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Definitions/QSampVerif_SteaneEncoder.lean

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

import Definitions.hex_e6.hex_7e.Def_CVQC_ExistingTheory_9d4be92576



/-!
# A Clifford encoder for the Steane code

The seven-wire circuit prepares three free binary check coefficients with
Hadamards. Its CNOT stages expand those coefficients into a word of the
check space and add the logical input to the word. The recursive circuit
applies this outer circuit across the input wires of seven inner blocks,
then runs the inner circuit inside each block.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity PauliBinary CSS
open scoped Matrix

/-- At depth one the check space is the seven-qubit row space. -/
lemma checks_one_eq : checks 1 = checkSpace := by
  ext x
  change (∀ i : Fin 7, block (n := 1) x i ∈ binDual (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) ∧
      blockParity (n := 1) x ∈ checkSpace ↔ x ∈ checkSpace
  have hDual (i : Fin 7) : block (n := 1) x i ∈ binDual (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) := by
    intro w hw
    rw [(Submodule.mem_bot (ZMod 2)).1 hw, zero_dotProduct]
  have hParity : blockParity (n := 1) x = x := by
    funext i
    change (∑ j : Fin 1, x ((finProdFinEquiv : Fin 7 × Fin 1 ≃ Fin 7) (i, j))) = x i
    rw [Fin.sum_univ_one]
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv]
  rw [hParity]
  exact and_iff_right hDual

private lemma checkSpace_card :
    (open Classical in (Finset.univ.filter fun x : Fin 7 → ZMod 2 => x ∈ checkSpace).card) = 8 := by
  classical
  let : Fintype checkSpace := Fintype.ofFinite _
  have hcard := Fintype.card_of_subtype (Finset.univ.filter fun x : Fin 7 → ZMod 2 => x ∈ checkSpace)
    (fun x => by simp : ∀ x, x ∈ (Finset.univ.filter fun x : Fin 7 → ZMod 2 => x ∈ checkSpace) ↔ x ∈ checkSpace)
  rw [← hcard, Module.card_eq_pow_finrank (K := ZMod 2), finrank_checkSpace, ZMod.card]
  decide

private noncomputable def hFactor : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private lemma base_normalization : logicalNormalization 1 = hFactor ^ 3 := by
  classical
  change ((Real.sqrt ((Finset.univ.filter fun x => x ∈ checks 1).card : ℝ))⁻¹ : ℝ) = hFactor ^ 3
  rw [checks_one_eq]
  change ((Real.sqrt ((Finset.univ.filter fun x : Fin 7 → ZMod 2 => x ∈ checkSpace).card : ℝ))⁻¹ : ℝ) = hFactor ^ 3
  rw [checkSpace_card]
  unfold hFactor
  norm_num only [Nat.cast_ofNat]
  rw [inv_pow, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
  congr 2
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hPos : 0 ≤ Real.sqrt 2 ^ 3 := by positivity
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hPos).1
  calc
    Real.sqrt 8 ^ 2 = 8 := h8
    _ = (Real.sqrt 2 ^ 3) ^ 2 := by rw [← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, h2]; norm_num

private def inputBits {n : ℕ} (i : Fin n) (b : Bool) : Qubits n :=
  Function.update (fun _ => false) i b

private def support {n : ℕ} (opened : Finset (Fin n)) (input y : Qubits n) : Prop :=
  ∀ i ∉ opened, y i = input i

private noncomputable def prepared {n : ℕ} (opened : Finset (Fin n)) (input : Qubits n) : QState n :=
  open Classical in fun y => if support opened input y then hFactor ^ opened.card else 0

private lemma prepared_empty {n : ℕ} (input : Qubits n) :
    prepared ∅ input = fun y => if y = input then 1 else 0 := by
  classical
  funext y
  unfold prepared support
  simp [funext_iff]

private lemma prepared_h {n : ℕ} {opened : Finset (Fin n)} (input : Qubits n) {j : Fin n}
    (hj : j ∉ opened) (hi : input j = false) :
    (Instr.h j).apply (prepared opened input) = prepared (insert j opened) input := by
  classical
  funext y
  have hfalse : support opened input (Function.update y j false) ↔ support (insert j opened) input y := by
    constructor
    · intro h i hi'
      have hiNot : i ≠ j ∧ i ∉ opened := by simpa using hi'
      simpa [Function.update_of_ne hiNot.1] using h i hiNot.2
    · intro h i hi'
      by_cases hEq : i = j
      · subst i; simp [hi]
      · simpa [Function.update_of_ne hEq] using h i (by simp [hEq, hi'])
  have htrue : ¬support opened input (Function.update y j true) := by
    intro h
    simpa [hi] using h j hj
  have hentry : hMat (y j) false = hFactor := by
    cases y j <;> simp [hMat, hFactor]
  change (∑ b : Bool, hMat (y j) b * prepared opened input (Function.update y j b)) = _
  simp only [Fintype.sum_bool, prepared, if_neg htrue, mul_zero, zero_add, hentry]
  by_cases h : support (insert j opened) input y
  · rw [if_pos h, if_pos (hfalse.2 h), Finset.card_insert_of_notMem hj, pow_succ, mul_comm]
  · rw [if_neg h, if_neg (fun hb => h (hfalse.1 hb)), mul_zero]

private structure CNOT (n : ℕ) where
  control : Fin n
  target : Fin n
  distinct : control ≠ target

private def CNOT.instr {n : ℕ} (g : CNOT n) : Instr n := .cnot g.control g.target g.distinct

private def CNOT.flip {n : ℕ} (g : CNOT n) (x : Qubits n) : Qubits n :=
  Function.update x g.target (xor (x g.target) (x g.control))

private def preimage {n : ℕ} : List (CNOT n) → Qubits n → Qubits n
  | [] => id
  | g :: gs => fun x => g.flip (preimage gs x)

private def cnotLayers {n : ℕ} (gs : List (CNOT n)) : Layered n :=
  gs.map fun g => [g.instr]

private lemma cnotLayers_apply {n : ℕ} (gs : List (CNOT n)) (ψ : QState n) (y : Qubits n) :
    runLayered (cnotLayers gs) ψ y = ψ (preimage gs y) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change runLayered (cnotLayers gs) (g.instr.apply ψ) y = _
    rw [ih]
    rfl

/-- The logical input is the third wire. The other input wires start in zero. -/
def baseInputWire : Fin 7 := 2

private def rowCnots : List (CNOT 7) :=
  [⟨0, 4, by decide⟩, ⟨3, 4, by decide⟩, ⟨1, 5, by decide⟩, ⟨3, 5, by decide⟩,
    ⟨0, 6, by decide⟩, ⟨1, 6, by decide⟩, ⟨3, 6, by decide⟩]

private def broadcastCnots : List (CNOT 7) :=
  [⟨2, 0, by decide⟩, ⟨2, 1, by decide⟩, ⟨2, 3, by decide⟩,
    ⟨2, 4, by decide⟩, ⟨2, 5, by decide⟩, ⟨2, 6, by decide⟩]

private def pivotCnots : List (CNOT 7) := [⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩]

private def baseCnots : List (CNOT 7) := rowCnots ++ broadcastCnots ++ pivotCnots

/-- The seven-wire encoder prepares three free check coefficients and uses CNOT
for the reversible linear map to the selected Steane coset. -/
def baseEncoder : Layered 7 := [[.h 0], [.h 1], [.h 3]] ++ cnotLayers baseCnots

private lemma base_prepare (b : Bool) :
    runLayered ([[.h 0], [.h 1], [.h 3]] : Layered 7)
        (fun y => if y = inputBits baseInputWire b then 1 else 0) =
      prepared {3, 1, 0} (inputBits baseInputWire b) := by
  rw [← prepared_empty]
  change (Instr.h 3).apply ((Instr.h 1).apply ((Instr.h 0).apply (prepared ∅ _))) = _
  rw [prepared_h _ (by decide) (by simp [inputBits, baseInputWire, Function.update_of_ne]),
    prepared_h _ (by decide) (by simp [inputBits, baseInputWire, Function.update_of_ne]),
    prepared_h _ (by decide) (by simp [inputBits, baseInputWire, Function.update_of_ne])]
  simp

private def preimageWord {n : ℕ} : List (CNOT n) → (Fin n → ZMod 2) → Fin n → ZMod 2
  | [] => id
  | g :: gs => fun x =>
      let y := preimageWord gs x
      Function.update y g.target (y g.target + y g.control)

private lemma bit_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma bit_xor (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp [h]

private lemma preimage_bits {n : ℕ} (gs : List (CNOT n)) (x : Fin n → ZMod 2) :
    preimage gs (bitsOfZMod x) = bitsOfZMod (preimageWord gs x) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [preimage, preimageWord, ih]
    funext i
    by_cases h : i = g.target
    · subst i
      simp [CNOT.flip, bitsOfZMod, bit_xor]
    · simp [CNOT.flip, Function.update_of_ne h, bitsOfZMod]

private lemma support_base_iff (b : Bool) (y : Qubits 7) :
    support {3, 1, 0} (inputBits baseInputWire b) y ↔ y 2 = b ∧ y 4 = false ∧
      y 5 = false ∧ y 6 = false := by
  constructor
  · intro h
    exact ⟨by simpa [inputBits, baseInputWire] using h 2 (by decide),
      by simpa [inputBits, baseInputWire] using h 4 (by decide),
      by simpa [inputBits, baseInputWire] using h 5 (by decide),
      by simpa [inputBits, baseInputWire] using h 6 (by decide)⟩
  · rintro ⟨h₂, h₄, h₅, h₆⟩ i hi
    fin_cases i <;> first | contradiction | simpa [inputBits, baseInputWire] using h₂ |
      simpa [inputBits, baseInputWire] using h₄ | simpa [inputBits, baseInputWire] using h₅ |
      simpa [inputBits, baseInputWire] using h₆

private def s₀ (x : Fin 7 → ZMod 2) : ZMod 2 := x 0 + x 2 + x 4 + x 6
private def s₁ (x : Fin 7 → ZMod 2) : ZMod 2 := x 1 + x 2 + x 5 + x 6
private def s₂ (x : Fin 7 → ZMod 2) : ZMod 2 := x 3 + x 4 + x 5 + x 6
private def inputParity (x : Fin 7 → ZMod 2) : ZMod 2 := x 2 + x 1 + x 0

private lemma syndrome_iff (x : Fin 7 → ZMod 2) :
    checkMatrix *ᵥ x = 0 ↔ s₀ x = 0 ∧ s₁ x = 0 ∧ s₂ x = 0 := by
  have h₀ : (checkMatrix *ᵥ x) 0 = s₀ x := by
    simp [checkMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, s₀]; ring
  have h₁ : (checkMatrix *ᵥ x) 1 = s₁ x := by
    simp [checkMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, s₁]; ring
  have h₂ : (checkMatrix *ᵥ x) 2 = s₂ x := by
    simp [checkMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, s₂]; ring
  constructor
  · intro h
    exact ⟨h₀.symm.trans (congrFun h 0), h₁.symm.trans (congrFun h 1), h₂.symm.trans (congrFun h 2)⟩
  · rintro ⟨h₀', h₁', h₂'⟩
    funext i
    fin_cases i
    · exact h₀.trans h₀'
    · exact h₁.trans h₁'
    · exact h₂.trans h₂'

private lemma preimageWord_append {n : ℕ} (gs hs : List (CNOT n)) (x : Fin n → ZMod 2) :
    preimageWord (gs ++ hs) x = preimageWord gs (preimageWord hs x) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, preimageWord, ih]

private lemma pivot_reverse (x : Fin 7 → ZMod 2) :
    preimageWord pivotCnots x = Function.update x 2 (inputParity x) := by
  funext i
  fin_cases i <;> rfl

private lemma broadcast_reverse (x : Fin 7 → ZMod 2) :
    preimageWord broadcastCnots x = fun i => if i = 2 then x i else x i + x 2 := by
  funext i
  fin_cases i <;> rfl

private lemma row_reverse (x : Fin 7 → ZMod 2) :
    preimageWord rowCnots x 2 = x 2 ∧
    preimageWord rowCnots x 4 = x 4 + x 3 + x 0 ∧
    preimageWord rowCnots x 5 = x 5 + x 3 + x 1 ∧
    preimageWord rowCnots x 6 = x 6 + x 3 + x 1 + x 0 := ⟨rfl, rfl, rfl, rfl⟩

private lemma input_after_reverse (x : Fin 7 → ZMod 2) :
    preimageWord baseCnots x 2 = inputParity x := by
  rw [baseCnots, preimageWord_append, preimageWord_append, (row_reverse _).1,
    broadcast_reverse, pivot_reverse]
  simp

private lemma check_after_reverse (x : Fin 7 → ZMod 2) :
    preimageWord baseCnots x 4 = s₁ x + s₂ x ∧
    preimageWord baseCnots x 5 = s₀ x + s₂ x ∧
    preimageWord baseCnots x 6 = s₀ x + s₁ x + s₂ x := by
  simp only [baseCnots, preimageWord_append]
  obtain ⟨_, h₄, h₅, h₆⟩ := row_reverse (preimageWord broadcastCnots (preimageWord pivotCnots x))
  rw [h₄, h₅, h₆, broadcast_reverse, pivot_reverse]
  have neq (i : Fin 7) (hi : i ≠ 2) : (Function.update x 2 (inputParity x)) i = x i :=
    Function.update_of_ne hi _ _
  simp only [if_neg (show (0 : Fin 7) ≠ 2 by decide),
    if_neg (show (1 : Fin 7) ≠ 2 by decide), if_neg (show (3 : Fin 7) ≠ 2 by decide),
    if_neg (show (4 : Fin 7) ≠ 2 by decide), if_neg (show (5 : Fin 7) ≠ 2 by decide),
    if_neg (show (6 : Fin 7) ≠ 2 by decide), neq (0 : Fin 7) (by decide), neq (1 : Fin 7) (by decide),
    neq (3 : Fin 7) (by decide), neq (4 : Fin 7) (by decide), neq (5 : Fin 7) (by decide),
    neq (6 : Fin 7) (by decide), Function.update_self]
  have h₂ : (2 : ZMod 2) = 0 := by decide
  have h₃ : (3 : ZMod 2) = 1 := by decide
  have h₄' : (4 : ZMod 2) = 0 := by decide
  have h₅' : (5 : ZMod 2) = 1 := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [s₀, s₁, s₂, inputParity]; ring_nf; simp [h₂, h₃, h₄', h₅'])

private lemma logicalParity_eq (x : Fin 7 → ZMod 2) :
    logicalParity x = decide (inputParity x + s₂ x = 1) := by
  unfold logicalParity
  congr 1
  change ((∑ i, x i) = 1) = _
  congr 1
  simp [Fin.sum_univ_succ, inputParity, s₂]; ring

private lemma base_support (x : Fin 7 → ZMod 2) (b : Bool) :
    support {3, 1, 0} (inputBits baseInputWire b) (preimage baseCnots (bitsOfZMod x)) ↔
      checkMatrix *ᵥ x = 0 ∧ logicalParity x = b := by
  rw [preimage_bits, support_base_iff, syndrome_iff, logicalParity_eq]
  obtain ⟨h₄, h₅, h₆⟩ := check_after_reverse x
  simp only [bitsOfZMod, input_after_reverse, h₄, h₅, h₆]
  have hFalse (a : ZMod 2) : decide (a = 1) = false ↔ a = 0 := by
    rcases bit_cases a with rfl | rfl <;> decide
  simp only [hFalse]
  constructor
  · rintro ⟨h, h₄, h₅, h₆⟩
    have hz₂ : s₂ x = 0 := by linear_combination h₄ + h₅ - h₆
    have hz₀ : s₀ x = 0 := by simpa [hz₂] using h₅
    have hz₁ : s₁ x = 0 := by simpa [hz₂] using h₄
    exact ⟨⟨hz₀, hz₁, hz₂⟩, by simpa [hz₂] using h⟩
  · rintro ⟨⟨hz₀, hz₁, hz₂⟩, h⟩
    simp_all

private lemma run_baseEncoder (b : Bool) (y : Qubits 7) :
    runLayered baseEncoder (fun x => if x = inputBits baseInputWire b then 1 else 0) y =
      prepared {3, 1, 0} (inputBits baseInputWire b) (preimage baseCnots y) := by
  rw [baseEncoder]
  change (List.foldl (fun st l => runLayer l st) _ (_ ++ _)) y = _
  rw [List.foldl_append]
  change runLayered (cnotLayers baseCnots) (runLayered [[.h 0], [.h 1], [.h 3]] _) y = _
  rw [base_prepare, cnotLayers_apply]

attribute [local irreducible] baseEncoder in
/-- The explicit H/CNOT circuit prepares either normalized logical basis state. -/
lemma baseEncoder_correct (b : Bool) :
    encodedState (N := 7 ^ 1) baseEncoder baseInputWire b = logicalState 1 b := by
  apply WithLp.ofLp_injective 2
  funext q
  obtain ⟨x, rfl⟩ := (bitsEquiv (7 ^ 1)).surjective q
  simp only [bitsEquiv_apply, encodedState, WithLp.ofLp_toLp]
  have hRun := run_baseEncoder b (bitsOfZMod x)
  simp only [inputBits] at hRun
  refine hRun.trans ?_
  rw [logicalState_amplitude, base_normalization]
  have hDual : x ∈ binDual (checks 1) ↔ checkMatrix *ᵥ x = 0 := by
    rw [checks_one_eq, mem_binDual_checkSpace_iff]
  unfold prepared
  rw [show ({3, 1, 0} : Finset (Fin 7)).card = 3 by decide]
  classical
  exact if_congr ((base_support x b).trans (and_congr hDual.symm Iff.rfl)) rfl rfl

/-- Move each instruction along a wire embedding. -/
def embedInstr {n m : ℕ} (e : Fin n ↪ Fin m) : Instr n → Instr m
  | .h i => .h (e i)
  | .s i => .s (e i)
  | .t i => .t (e i)
  | .x i => .x (e i)
  | .cnot i j hij => .cnot (e i) (e j) (fun h => hij (e.injective h))

/-- Run a circuit on the embedded wires of a larger register. -/
def embedCircuit {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) : Layered m :=
  c.map (List.map (embedInstr e))

/-- Replace the selected bits and leave the remaining configuration fixed. -/
noncomputable def replaceBits {n m : ℕ} (e : Fin n ↪ Fin m) (outside : Qubits m)
    (inside : Qubits n) : Qubits m := by
  classical
  exact fun j => if h : ∃ i : Fin n, e i = j then inside h.choose else outside j

@[simp] lemma replaceBits_inside {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y : Qubits n)
    (i : Fin n) : replaceBits e x y (e i) = y i := by
  classical
  unfold replaceBits
  rw [dif_pos (show ∃ j : Fin n, e j = e i from ⟨i, rfl⟩)]
  congr 1
  exact e.injective (Exists.choose_spec (p := fun j : Fin n => e j = e i) ⟨i, rfl⟩)

lemma replaceBits_outside {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y : Qubits n)
    (j : Fin m) (hj : ¬∃ i, e i = j) : replaceBits e x y j = x j := by
  classical
  unfold replaceBits
  rw [dif_neg hj]

lemma replaceBits_restrict {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) :
    replaceBits e x (x ∘ e) = x := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    exact replaceBits_inside e x (x ∘ e) i
  · exact replaceBits_outside e x (x ∘ e) j hj

private lemma replaceBits_update {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m)
    (y : Qubits n) (i : Fin n) (b : Bool) :
    replaceBits e x (Function.update y i b) = Function.update (replaceBits e x y) (e i) b := by
  funext j
  by_cases hj : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := hj
    by_cases hki : k = i
    · subst k; simp
    · rw [replaceBits_inside, Function.update_of_ne hki,
        Function.update_of_ne (fun h => hki (e.injective h)), replaceBits_inside]
  · have hji : j ≠ e i := fun h => hj ⟨i, h.symm⟩
    rw [replaceBits_outside e x _ j hj, Function.update_of_ne hji, replaceBits_outside e x y j hj]

private lemma apply1_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (U : Matrix Bool Bool ℂ) (i : Fin n)
    (x : Qubits m) (ψ : QState m) :
    (fun y => apply1 U (e i) ψ (replaceBits e x y)) =
      apply1 U i (fun y => ψ (replaceBits e x y)) := by
  funext y
  simp [apply1, ← replaceBits_update]

private lemma cnot_fiber {n m : ℕ} (e : Fin n ↪ Fin m) {i j : Fin n} (hij : i ≠ j)
    (x : Qubits m) (ψ : QState m) :
    (fun y => cnotState (e i) (e j) (fun h => hij (e.injective h)) ψ (replaceBits e x y)) =
      cnotState i j hij (fun y => ψ (replaceBits e x y)) := by
  funext y
  simp [cnotState, ← replaceBits_update]

private lemma instr_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (g : Instr n) (x : Qubits m)
    (ψ : QState m) :
    (fun y => (embedInstr e g).apply ψ (replaceBits e x y)) =
      g.apply (fun y => ψ (replaceBits e x y)) := by
  cases g
  · exact apply1_fiber e _ _ x ψ
  · exact apply1_fiber e _ _ x ψ
  · exact apply1_fiber e _ _ x ψ
  · exact apply1_fiber e _ _ x ψ
  · exact cnot_fiber e (by assumption) x ψ

private lemma runLayer_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (l : List (Instr n))
    (x : Qubits m) (ψ : QState m) :
    (fun y => runLayer (l.map (embedInstr e)) ψ (replaceBits e x y)) =
      runLayer l (fun y => ψ (replaceBits e x y)) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    change (fun y => runLayer (l.map (embedInstr e)) ((embedInstr e g).apply ψ) (replaceBits e x y)) =
      runLayer l (g.apply (fun y => ψ (replaceBits e x y)))
    rw [ih, instr_fiber]

/-- Evaluating an embedded circuit on a fixed outside configuration is the same as
running the original circuit on the amplitudes in that fiber. -/
lemma runEmbedded_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) (x : Qubits m)
    (ψ : QState m) :
    (fun y => runLayered (embedCircuit e c) ψ (replaceBits e x y)) =
      runLayered c (fun y => ψ (replaceBits e x y)) := by
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    change (fun y => runLayered (embedCircuit e c) (runLayer (l.map (embedInstr e)) ψ)
      (replaceBits e x y)) = runLayered c (runLayer l (fun y => ψ (replaceBits e x y)))
    rw [ih, runLayer_fiber]

lemma runEmbedded_apply {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) (ψ : QState m) (x : Qubits m) :
    runLayered (embedCircuit e c) ψ x = runLayered c (fun y => ψ (replaceBits e x y)) (x ∘ e) := by
  have h := congrFun (runEmbedded_fiber e c x ψ) (x ∘ e)
  rwa [replaceBits_restrict] at h


/-- The `j`-th wire in Steane block `i` is numbered by its row-major index. -/
def blockWire (v : ℕ) (i : Fin 7) : Fin (7 ^ v) ↪ Fin (7 ^ (v + 1)) where
  toFun j := Fin.cast (pow_succ' 7 v).symm (finProdFinEquiv (i, j))
  inj' := by
    intro j k h
    have hPair : (i, j) = (i, k) := finProdFinEquiv.injective (Fin.cast_injective (pow_succ' 7 v).symm h)
    exact congrArg Prod.snd hPair

/-- The logical input wire, recursively selected in the third inner block. -/
def encoderInput : (v : ℕ) → Fin (7 ^ v)
  | 0 => 0
  | 1 => baseInputWire
  | v + 2 => blockWire (v + 1) baseInputWire (encoderInput (v + 1))

/-- The input wire of each block forms the outer seven-wire register. -/
def outerWires (v : ℕ) : Fin 7 ↪ Fin (7 ^ (v + 1)) where
  toFun i := blockWire v i (encoderInput v)
  inj' := by
    intro i j h
    have hPair : (i, encoderInput v) = (j, encoderInput v) :=
      finProdFinEquiv.injective (Fin.cast_injective (pow_succ' 7 v).symm h)
    exact congrArg Prod.fst hPair

/-- Apply the base encoder across the seven block input wires, then encode inside each block. -/
def encoder : (v : ℕ) → Layered (7 ^ v)
  | 0 => []
  | 1 => baseEncoder
  | v + 2 => embedCircuit (outerWires (v + 1)) baseEncoder ++
      (List.ofFn fun i => embedCircuit (blockWire (v + 1) i) (encoder (v + 1))).flatten

private lemma baseEncoder_singleton {l : List (Instr 7)} (hl : l ∈ baseEncoder) : l.length = 1 := by
  simp only [baseEncoder, cnotLayers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hl
  rcases hl with (rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> rfl

private lemma embedCircuit_singleton {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n)
    (h : ∀ l ∈ c, l.length = 1) {l : List (Instr m)} (hl : l ∈ embedCircuit e c) : l.length = 1 := by
  simp only [embedCircuit, List.mem_map] at hl
  obtain ⟨l, hm, rfl⟩ := hl
  simpa using h l hm

private lemma encoder_singleton : ∀ (v : ℕ) (l : List (Instr (7 ^ v))), l ∈ encoder v → l.length = 1
  | 0, l, hl => by simp [encoder] at hl
  | 1, l, hl => baseEncoder_singleton hl
  | v + 2, l, hl => by
    simp only [encoder, List.mem_append, List.mem_flatten, List.mem_ofFn] at hl
    rcases hl with h | ⟨_, ⟨i, rfl⟩, h⟩
    · exact embedCircuit_singleton _ _ (fun _ h => baseEncoder_singleton h) h
    · exact embedCircuit_singleton _ _ (fun c h => encoder_singleton (v + 1) c h) h

/-- Every circuit layer contains a single gate and is well formed. -/
lemma encoder_layerOk (v : ℕ) (l : List (Instr (7 ^ v))) (hl : l ∈ encoder v) : LayerOk l := by
  obtain ⟨g, rfl⟩ := List.length_eq_one_iff.1 (encoder_singleton v l hl)
  simp [LayerOk]

end QSampVerif.Steane


