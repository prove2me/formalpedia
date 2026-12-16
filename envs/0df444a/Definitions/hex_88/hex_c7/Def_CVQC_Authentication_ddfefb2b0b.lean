-- Prove2me | Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
-- name    : CVQC_Authentication_ddfefb2b0b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T17:29:56.218027+00:00
-- url     : https://prove2.me/theorems/88c76ed4-875c-5767-889b-8b0db1fbc390
-- title:
--   Pauli secrecy, trap states, and authenticated program codes
-- statement:
--   - **Pauli Secrecy.** The phase-free pad on the data register, using binary computational-basis indices.
--   - **Circuit Code Parser.** The gate records of the layered circuit, with layer-count fields removed.
--   - **Program Code.** Fixed unary-sized record width. Opcode and operands use separate one-hot fields.
--   - **Distillation Trap Zero.** The three plaintext blocks, ordered as data, zero traps, and plus traps.
--
--   The corresponding formal source files are [Lem_QSampVerif_PauliSecrecy](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PauliSecrecy.lean), [Lem_QSampVerif_CircuitCodeParser](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CircuitCodeParser.lean), [Lem_QSampVerif_NativeProgramCode](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeProgramCode.lean), [Lem_QSampVerif_DistillationTrapZero](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationTrapZero.lean), [Lem_QSampVerif_DistillationTrapPairs](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationTrapPairs.lean), [Lem_QSampVerif_DistillationTrapHadamard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationTrapHadamard.lean), [Lem_QSampVerif_ExtendedPauliDilation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliDilation.lean), [Lem_QSampVerif_TrapCodeHomomorphism](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapCodeHomomorphism.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_PauliSecrecy.lean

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

import Definitions.hex_95.hex_24.Def_QSampVerif_PauliBinary
import Definitions.hex_ca.hex_4d.Def_QSampVerif_TargetCircuit
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Theorems.hex_11.hex_97.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime
import Definitions.hex_6d.hex_ac.Def_QSampVerif_E261ClockStackGrowth
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_e6.hex_7e.Def_CVQC_ExistingTheory_9d4be92576


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_PauliSecrecy


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Stabilizer PauliBinary
open scoped Matrix Kronecker

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2

private theorem cvqcPrivate1_word_add_self {n : ℕ} (a : cvqcPrivate1_Word n) : a + a = 0 := by
  funext i
  exact (CharTwo.add_eq_zero).mpr (rfl : a i = a i)

private theorem cvqcPrivate1_word_eq_add_iff {n : ℕ} (p q x : cvqcPrivate1_Word n) : p = q + x ↔ q = p + x := by
  constructor <;> intro h <;> rw [h, add_assoc, cvqcPrivate1_word_add_self, add_zero]

private theorem cvqcPrivate1_sign_real (a : ZMod 2) : star (sign a) = sign a := by
  by_cases ha : a = 0 <;> simp [sign, ha]

theorem sum_sign_pairing {n : ℕ} (u : cvqcPrivate1_Word n) :
    (∑ z : cvqcPrivate1_Word n, sign (z ⬝ᵥ u)) = if u = 0 then (Fintype.card (cvqcPrivate1_Word n) : ℂ) else 0 := by
  by_cases h : u = 0
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hi' : u i = 1 := by
      have hBit (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
      exact (hBit (u i)).resolve_left hi
    let unit : cvqcPrivate1_Word n := Pi.single i 1
    have hSign (z : cvqcPrivate1_Word n) : sign ((z + unit) ⬝ᵥ u) = -sign (z ⬝ᵥ u) := by
      rw [add_dotProduct, sign_add]
      simp [unit, single_dotProduct, hi']
    have hShift := Equiv.sum_comp (Equiv.addRight unit) (fun z : cvqcPrivate1_Word n => sign (z ⬝ᵥ u))
    change (∑ z : cvqcPrivate1_Word n, sign ((z + unit) ⬝ᵥ u)) = _ at hShift
    simp_rw [hSign, Finset.sum_neg_distrib] at hShift
    linear_combination -(1 / 2 : ℂ) * hShift

/-- The phase-free pad on the data register, using binary computational-basis indices. -/
def binaryPad {n : ℕ} (x z : cvqcPrivate1_Word n) : Matrix (cvqcPrivate1_Word n) (cvqcPrivate1_Word n) ℂ :=
  Matrix.of fun p q => if q = p + x then sign (z ⬝ᵥ q) else 0

/-- Relabeling the data basis identifies the binary pad with the original Pauli matrices. -/
theorem binaryPad_entry {n : ℕ} (x z p q : cvqcPrivate1_Word n) :
    binaryPad x z p q = ((xString x).toMatrix * (zString z).toMatrix)
      (bitsOfZMod p) (bitsOfZMod q) := by
  simp only [binaryPad, Matrix.of_apply, mul_entry, xWord_xString, xWord_zString,
    zWord_xString, zWord_zString, scalar_xString, scalar_zString, add_zero, zero_add,
    zero_dotProduct, one_mul]
  simp only [cvqcPrivate1_word_eq_add_iff p q x]

private theorem cvqcPrivate1_pad_ref_entry {n : ℕ} {R : Type*} [DecidableEq R] (x z p q : cvqcPrivate1_Word n) (u v : R) :
    (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) (p, u) (q, v) =
      if (q, v) = (p + x, u) then sign (z ⬝ᵥ q) else 0 := by
  rw [Matrix.kronecker_apply]
  by_cases h : u = v
  · subst v
    simp [binaryPad, Prod.ext_iff]
  · simp [binaryPad, Prod.ext_iff, h, Ne.symm h]

private theorem cvqcPrivate1_conjugation_entry {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (x z p q : cvqcPrivate1_Word n) (u v : R) (ρ : Matrix (cvqcPrivate1_Word n × R) (cvqcPrivate1_Word n × R) ℂ) :
    ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ)
      (p, u) (q, v) = sign (z ⬝ᵥ (p + q)) * ρ (p + x, u) (q + x, v) := by
  let P := binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)
  change (P * ρ * Pᴴ) (p, u) (q, v) = _
  have hP (a b : cvqcPrivate1_Word n) (i j : R) : P (a, i) (b, j) =
      if (b, j) = (a + x, i) then sign (z ⬝ᵥ b) else 0 := cvqcPrivate1_pad_ref_entry x z a b i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (q + x, v)]
  · rw [Matrix.conjTranspose_apply, hP, if_pos rfl, cvqcPrivate1_sign_real, Matrix.mul_apply,
      Finset.sum_eq_single (p + x, u)]
    · rw [hP, if_pos rfl]
      have hWord : p + x + (q + x) = p + q := by
        calc
          _ = p + q + (x + x) := by abel
          _ = _ := by rw [cvqcPrivate1_word_add_self, add_zero]
      have hSign : sign (z ⬝ᵥ (p + x)) * sign (z ⬝ᵥ (q + x)) = sign (z ⬝ᵥ (p + q)) := by
        rw [← sign_add, ← dotProduct_add, hWord]
      rw [mul_right_comm, hSign]
    · rintro ⟨a, i⟩ _ h
      rw [hP, if_neg h, zero_mul]
    · simp
  · rintro ⟨a, i⟩ _ h
    rw [Matrix.conjTranspose_apply, hP, if_neg h, star_zero, mul_zero]
  · simp

/-- A uniformly random Pauli one-time pad makes the data register maximally mixed and
independent of the reference, with the reference's partial trace preserved. The identity is
linear and applies to arbitrary input operators, including off-diagonal cross operators. -/
theorem pauli_one_time_pad_secrecy {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Matrix (cvqcPrivate1_Word n × R) (cvqcPrivate1_Word n × R) ℂ) :
    (1 / (Fintype.card (cvqcPrivate1_Word n) : ℂ) ^ 2) • (∑ x : cvqcPrivate1_Word n, ∑ z : cvqcPrivate1_Word n,
      (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
      Matrix.of fun p q => if p.1 = q.1 then
        (1 / (Fintype.card (cvqcPrivate1_Word n) : ℂ)) * ∑ a : cvqcPrivate1_Word n, ρ (a, p.2) (a, q.2) else 0 := by
  ext ⟨p, u⟩ ⟨q, v⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.of_apply]
  simp_rw [cvqcPrivate1_conjugation_entry, ← Finset.sum_mul, sum_sign_pairing]
  have hSame : p + q = 0 ↔ p = q := by
    refine ⟨fun h => funext fun i => CharTwo.add_eq_zero.mp (congrFun h i), ?_⟩
    rintro rfl
    exact cvqcPrivate1_word_add_self _
  simp only [hSame]
  split_ifs with h
  · subst q
    simp_rw [← Finset.mul_sum]
    have hReindex : (∑ a : cvqcPrivate1_Word n, ρ (p + a, u) (p + a, v)) = ∑ a : cvqcPrivate1_Word n, ρ (a, u) (a, v) :=
      Equiv.sum_comp (Equiv.addLeft p) (fun a : cvqcPrivate1_Word n => ρ (a, u) (a, v))
    rw [hReindex]
    have hCard : (Fintype.card (cvqcPrivate1_Word n) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  · simp

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CircuitCodeParser


set_option autoImplicit false

namespace QSampVerif.CircuitCodeParser

open QAlgorithms QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

/-- The gate records of the layered circuit, with layer-count fields removed. -/
def flattenCode {n : ℕ} (layers : Layered n) : Str := layers.flatten.flatMap encInstr

private theorem cvqcPrivate2_flatMap_eq_flatten {α β : Type} (xs : List α) (f : α → List β) :
    xs.flatMap f = (xs.map f).flatten := by
  induction xs <;> simp_all

private theorem cvqcPrivate2_encCirc_eq {n : ℕ} (layers : Layered n) :
    encCirc layers = encNat layers.length ++ layers.flatMap encLayer := by
  simp [encCirc, encStr, cvqcPrivate2_flatMap_eq_flatten]

private theorem cvqcPrivate2_encLayer_eq {n : ℕ} (gates : List (Instr n)) :
    encLayer gates = encNat gates.length ++ gates.flatMap encInstr := by
  simp [encLayer, encStr, cvqcPrivate2_flatMap_eq_flatten]

private inductive cvqcPrivate2_Stack where
  | input | layers | gates | reversed | output
  deriving DecidableEq

private instance cvqcPrivate2_instFintypeStack : Fintype cvqcPrivate2_Stack where
  elems := {.input, .layers, .gates, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate2_Label where
  | readCount (layer : Bool) | next (layer : Bool)
  | tag (i : Fin 5) | wire (second : Bool) | finish
  deriving DecidableEq, Fintype

private def cvqcPrivate2_counter (layer : Bool) : cvqcPrivate2_Stack := if layer then .layers else .gates
private def cvqcPrivate2_onCount (layer : Bool) : cvqcPrivate2_Label := if layer then .readCount false else .tag 0
private def cvqcPrivate2_onExhausted (layer : Bool) : cvqcPrivate2_Label := if layer then .finish else .next true
private def cvqcPrivate2_wireNext (second : Bool) : cvqcPrivate2_Label := if second then .wire false else .next false
private def cvqcPrivate2_tagDone (tag : Fin 5) : Stmt cvqcPrivate2_Stack cvqcPrivate2_Label :=
  write ((encNat tag.val).map fun b => (.reversed, b)) (jump (.wire (decide (tag = 4))))

private def cvqcPrivate2_program : cvqcPrivate2_Label → Stmt cvqcPrivate2_Stack cvqcPrivate2_Label
  | .readCount layer => scanUnary .input [(cvqcPrivate2_counter layer, true)] (.readCount layer) (jump (.next layer))
  | .next layer => onPop (cvqcPrivate2_counter layer) (fun _ => jump (cvqcPrivate2_onCount layer)) (jump (cvqcPrivate2_onExhausted layer))
  | .tag i => countUnary .input cvqcPrivate2_Label.tag (fun i => i + 1) cvqcPrivate2_tagDone cvqcPrivate2_tagDone i
  | .wire second => scanUnary .input [(.reversed, true)] (.wire second)
      (write [(.reversed, false)] (jump (cvqcPrivate2_wireNext second)))
  | .finish => sweep .reversed (fun bit => [(.output, bit)]) .finish .halt

private abbrev cvqcPrivate2_Config := Cfg cvqcPrivate2_Stack cvqcPrivate2_Label
private abbrev cvqcPrivate2_Run (a b : cvqcPrivate2_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate2_program) a (some b) t

private def cvqcPrivate2_store (inp layers gates rev out : Str) : Stacks cvqcPrivate2_Stack
  | .input => inp
  | .layers => layers
  | .gates => gates
  | .reversed => rev
  | .output => out

private def cvqcPrivate2_live (inp : Str) (layers gates : ℕ) (rev : Str) : Stacks cvqcPrivate2_Stack :=
  cvqcPrivate2_store inp (unary layers) (unary gates) rev []

private theorem cvqcPrivate2_input_update (inp new : Str) (ls gs : ℕ) (rev : Str) :
    Function.update (cvqcPrivate2_live inp ls gs rev) .input new = cvqcPrivate2_live new ls gs rev := by
  funext k
  cases k <;> rfl

private theorem cvqcPrivate2_write_reversed (word inp : Str) (ls gs : ℕ) (rev : Str) :
    deposit (word.map fun b => (cvqcPrivate2_Stack.reversed, b)) (cvqcPrivate2_live inp ls gs rev) =
      cvqcPrivate2_live inp ls gs (word.reverse ++ rev) := by
  funext k
  rw [deposit_apply]
  cases k <;> simp [cvqcPrivate2_live, cvqcPrivate2_store, List.filterMap_map]

private def cvqcPrivate2_countRun (layer : Bool) (n : ℕ) (inp : Str) (ls gs : ℕ) (rev : Str) :
    cvqcPrivate2_Run (cfg (.readCount layer) (cvqcPrivate2_live (encNat n ++ inp) ls gs rev))
      (cfg (.next layer) (cvqcPrivate2_live inp (ls + (if layer then n else 0))
        (gs + (if layer then 0 else n)) rev)) (n + 1) := by
  let S := cvqcPrivate2_live (encNat n ++ inp) ls gs rev
  have h := scanUnaryExecution cvqcPrivate2_program cvqcPrivate2_Stack.input [(cvqcPrivate2_counter layer, true)] (.readCount layer)
    (jump (.next layer)) rfl (by cases layer <;> decide) S n inp (by simp [S, cvqcPrivate2_live, cvqcPrivate2_store, encNat])
  rw [stepAux_jump] at h
  have hSt : deposit (List.replicate n [(cvqcPrivate2_counter layer, true)]).flatten
      (Function.update S .input inp) =
      cvqcPrivate2_live inp (ls + (if layer then n else 0)) (gs + (if layer then 0 else n)) rev := by
    funext k
    rw [deposit_replicate_apply]
    cases layer <;> cases k <;> simp [S, cvqcPrivate2_live, cvqcPrivate2_store, cvqcPrivate2_counter, unary, Nat.add_comm]
  rwa [hSt] at h

private def cvqcPrivate2_popCounter (layer : Bool) (n ls gs : ℕ) (inp rev : Str) :
    cvqcPrivate2_Run (cfg (.next layer) (cvqcPrivate2_live inp (ls + (if layer then n + 1 else 0))
      (gs + (if layer then 0 else n + 1)) rev))
      (cfg (cvqcPrivate2_onCount layer) (cvqcPrivate2_live inp (ls + (if layer then n else 0))
        (gs + (if layer then 0 else n)) rev)) 1 := by
  cases layer
  · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
    have hCount : cvqcPrivate2_live inp ls (gs + (n + 1)) rev .gates = true :: unary (gs + n) := rfl
    apply oneStep
    change some (stepAux (cvqcPrivate2_program (.next false)) none _) = _
    rw [cvqcPrivate2_program, show cvqcPrivate2_counter false = .gates from rfl, stepAux_onPop, hCount]
    change some (stepAux (jump (cvqcPrivate2_onCount false)) (some true) _) = _
    rw [stepAux_jump]
    congr 2
    funext k
    cases k <;> simp [cvqcPrivate2_live, cvqcPrivate2_store]
  · simp only [if_true, Nat.add_zero]
    have hCount : cvqcPrivate2_live inp (ls + (n + 1)) gs rev .layers = true :: unary (ls + n) := rfl
    apply oneStep
    change some (stepAux (cvqcPrivate2_program (.next true)) none _) = _
    rw [cvqcPrivate2_program, show cvqcPrivate2_counter true = .layers from rfl, stepAux_onPop, hCount]
    change some (stepAux (jump (cvqcPrivate2_onCount true)) (some true) _) = _
    rw [stepAux_jump]
    congr 2
    funext k
    cases k <;> simp [cvqcPrivate2_live, cvqcPrivate2_store]

private def cvqcPrivate2_stopCounter (layer : Bool) (inp : Str) (ls gs : ℕ) (rev : Str)
    (hZero : cvqcPrivate2_live inp ls gs rev (cvqcPrivate2_counter layer) = []) :
    cvqcPrivate2_Run (cfg (.next layer) (cvqcPrivate2_live inp ls gs rev))
      (cfg (cvqcPrivate2_onExhausted layer) (cvqcPrivate2_live inp ls gs rev)) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate2_program (.next layer)) none _) = _
  rw [cvqcPrivate2_program, stepAux_onPop, hZero]
  rfl

private def cvqcPrivate2_tagRun (tag : Fin 5) (inp : Str) (ls gs : ℕ) (rev : Str) :
    cvqcPrivate2_Run (cfg (.tag 0) (cvqcPrivate2_live (encNat tag.val ++ inp) ls gs rev))
      (cfg (.wire (decide (tag = 4))) (cvqcPrivate2_live inp ls gs ((encNat tag.val).reverse ++ rev))) (tag.val + 1) := by
  let S := cvqcPrivate2_live (encNat tag.val ++ inp) ls gs rev
  have h := countUnaryExecution cvqcPrivate2_program cvqcPrivate2_Stack.input cvqcPrivate2_Label.tag (fun t => t + 1)
    cvqcPrivate2_tagDone cvqcPrivate2_tagDone (fun _ => rfl) 0 S tag.val inp (by simp [S, cvqcPrivate2_live, cvqcPrivate2_store, encNat])
  have hTag : ((fun t : Fin 5 => t + 1)^[tag.val]) 0 = tag := by
    fin_cases tag <;> decide
  rw [hTag, cvqcPrivate2_tagDone, cvqcPrivate2_input_update, stepAux_write, stepAux_jump, cvqcPrivate2_write_reversed] at h
  exact h

private def cvqcPrivate2_wireRun (second : Bool) (n : ℕ) (inp : Str) (ls gs : ℕ) (rev : Str) :
    cvqcPrivate2_Run (cfg (.wire second) (cvqcPrivate2_live (encNat n ++ inp) ls gs rev))
      (cfg (cvqcPrivate2_wireNext second) (cvqcPrivate2_live inp ls gs ((encNat n).reverse ++ rev))) (n + 1) := by
  let S := cvqcPrivate2_live (encNat n ++ inp) ls gs rev
  have h := scanUnaryExecution cvqcPrivate2_program cvqcPrivate2_Stack.input [(cvqcPrivate2_Stack.reversed, true)] (.wire second)
    (write [(.reversed, false)] (jump (cvqcPrivate2_wireNext second))) rfl (by simp) S n inp
      (by simp [S, cvqcPrivate2_live, cvqcPrivate2_store, encNat])
  rw [cvqcPrivate2_input_update, stepAux_write, stepAux_jump] at h
  have hStates : deposit (List.replicate n [(cvqcPrivate2_Stack.reversed, true)]).flatten (cvqcPrivate2_live inp ls gs rev) =
      cvqcPrivate2_live inp ls gs (unary n ++ rev) := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [cvqcPrivate2_live, cvqcPrivate2_store, unary]
  rw [hStates] at h
  change cvqcPrivate2_Run _ (cfg _ (deposit ([false].map fun b => (cvqcPrivate2_Stack.reversed, b))
    (cvqcPrivate2_live inp ls gs (unary n ++ rev)))) _ at h
  rw [cvqcPrivate2_write_reversed [false]] at h
  simpa [S, encNat, unary, List.reverse_append, List.cons_append] using h

private theorem cvqcPrivate2_unary_field_length (n : ℕ) : (encNat n).length = n + 1 := by simp [encNat]

private def cvqcPrivate2_oneWireGate (tag : Fin 5) (h : tag ≠ 4) (w : ℕ) (inp : Str) (ls gs : ℕ)
    (rev : Str) :
    cvqcPrivate2_Run (cfg (.tag 0) (cvqcPrivate2_live ((encNat tag.val ++ encNat w) ++ inp) ls gs rev))
      (cfg (.next false) (cvqcPrivate2_live inp ls gs ((encNat tag.val ++ encNat w).reverse ++ rev)))
      ((encNat tag.val ++ encNat w).length) := by
  have hTag := cvqcPrivate2_tagRun tag (encNat w ++ inp) ls gs rev
  rw [show decide (tag = 4) = false from decide_eq_false h] at hTag
  have hWire := cvqcPrivate2_wireRun false w inp ls gs ((encNat tag.val).reverse ++ rev)
  have hRun := thenRun hTag hWire
  simpa only [List.append_assoc, List.reverse_append, List.length_append, cvqcPrivate2_wireNext,
    Bool.false_eq_true, if_false, cvqcPrivate2_unary_field_length] using hRun

private def cvqcPrivate2_cnotGate (a b : ℕ) (inp : Str) (ls gs : ℕ) (rev : Str) :
    cvqcPrivate2_Run (cfg (.tag 0) (cvqcPrivate2_live ((encNat 4 ++ encNat a ++ encNat b) ++ inp) ls gs rev))
      (cfg (.next false) (cvqcPrivate2_live inp ls gs ((encNat 4 ++ encNat a ++ encNat b).reverse ++ rev)))
      ((encNat 4 ++ encNat a ++ encNat b).length) := by
  have hTag := cvqcPrivate2_tagRun 4 (encNat a ++ (encNat b ++ inp)) ls gs rev
  have hWire₁ := cvqcPrivate2_wireRun true a (encNat b ++ inp) ls gs ((encNat 4).reverse ++ rev)
  have hRun := thenRun (thenRun hTag hWire₁)
    (cvqcPrivate2_wireRun false b inp ls gs ((encNat a).reverse ++ ((encNat 4).reverse ++ rev)))
  have hTagValue : (4 : Fin 5).val = 4 := rfl
  simpa only [List.append_assoc, List.reverse_append, List.length_append, cvqcPrivate2_wireNext,
    Bool.false_eq_true, if_false, cvqcPrivate2_unary_field_length, Nat.add_assoc, hTagValue] using hRun

private def cvqcPrivate2_instructionRun {n : ℕ} (g : Instr n) (inp : Str) (ls gs : ℕ) (rev : Str) :
    cvqcPrivate2_Run (cfg (.tag 0) (cvqcPrivate2_live (encInstr g ++ inp) ls gs rev))
      (cfg (.next false) (cvqcPrivate2_live inp ls gs ((encInstr g).reverse ++ rev))) (encInstr g).length := by
  cases g with
  | h i => exact cvqcPrivate2_oneWireGate 0 (by decide) i.val inp ls gs rev
  | s i => exact cvqcPrivate2_oneWireGate 1 (by decide) i.val inp ls gs rev
  | t i => exact cvqcPrivate2_oneWireGate 2 (by decide) i.val inp ls gs rev
  | x i => exact cvqcPrivate2_oneWireGate 3 (by decide) i.val inp ls gs rev
  | cnot i j _ => exact cvqcPrivate2_cnotGate i.val j.val inp ls gs rev

private def cvqcPrivate2_gateListRun {n : ℕ} (gates : List (Instr n)) (inp : Str) (ls : ℕ) (rev : Str) :
    cvqcPrivate2_Run (cfg (.next false) (cvqcPrivate2_live (gates.flatMap encInstr ++ inp) ls gates.length rev))
      (cfg (.next true) (cvqcPrivate2_live inp ls 0 ((gates.flatMap encInstr).reverse ++ rev)))
      ((gates.flatMap encInstr).length + gates.length + 1) := by
  induction gates generalizing rev with
  | nil =>
    exact cvqcPrivate2_stopCounter false inp ls 0 rev rfl
  | cons g gs ih =>
    let tail := gs.flatMap encInstr ++ inp
    have hPop := cvqcPrivate2_popCounter false gs.length ls 0 (encInstr g ++ tail) rev
    have hPop' : cvqcPrivate2_Run (cfg (.next false) (cvqcPrivate2_live (encInstr g ++ tail) ls (gs.length + 1) rev))
        (cfg (.tag 0) (cvqcPrivate2_live (encInstr g ++ tail) ls gs.length rev)) 1 := by
      simpa [cvqcPrivate2_onCount] using hPop
    have hGate := cvqcPrivate2_instructionRun g tail ls gs.length rev
    have hTail := ih ((encInstr g).reverse ++ rev)
    have hRun := thenRun (thenRun hPop' hGate) hTail
    simp only [List.flatMap_cons, List.reverse_append, List.length_append, List.append_assoc,
      List.length_cons]
    exact weaken hRun (by omega)

private def cvqcPrivate2_layerRun {n : ℕ} (gates : List (Instr n)) (inp : Str) (ls : ℕ) (rev : Str) :
    cvqcPrivate2_Run (cfg (.readCount false) (cvqcPrivate2_live (encLayer gates ++ inp) ls 0 rev))
      (cfg (.next true) (cvqcPrivate2_live inp ls 0 ((gates.flatMap encInstr).reverse ++ rev)))
      ((encLayer gates).length + gates.length + 1) := by
  let tail := gates.flatMap encInstr ++ inp
  have hRead := cvqcPrivate2_countRun false gates.length tail ls 0 rev
  have hRead' : cvqcPrivate2_Run (cfg (.readCount false) (cvqcPrivate2_live (encNat gates.length ++ tail) ls 0 rev))
      (cfg (.next false) (cvqcPrivate2_live tail ls gates.length rev)) (gates.length + 1) := by
    simpa using hRead
  have h := thenRun hRead' (cvqcPrivate2_gateListRun gates inp ls rev)
  rw [cvqcPrivate2_encLayer_eq, List.append_assoc, List.length_append, cvqcPrivate2_unary_field_length]
  exact weaken h (by omega)

private def cvqcPrivate2_layerListRun {n : ℕ} (layers : Layered n) (inp rev : Str) :
    cvqcPrivate2_Run (cfg (.next true) (cvqcPrivate2_live (layers.flatMap encLayer ++ inp) layers.length 0 rev))
      (cfg .finish (cvqcPrivate2_live inp 0 0 ((flattenCode layers).reverse ++ rev)))
      ((layers.flatMap encLayer).length + layers.flatten.length + 2 * layers.length + 1) := by
  induction layers generalizing rev with
  | nil =>
    simp only [flattenCode, List.flatMap_nil, List.nil_append, List.reverse_nil, List.length_nil,
      List.flatten_nil, Nat.mul_zero, Nat.zero_add]
    exact cvqcPrivate2_stopCounter true inp 0 0 rev rfl
  | cons l ls ih =>
    let tail := ls.flatMap encLayer ++ inp
    have hPop := cvqcPrivate2_popCounter true ls.length 0 0 (encLayer l ++ tail) rev
    have hPop' : cvqcPrivate2_Run (cfg (.next true) (cvqcPrivate2_live (encLayer l ++ tail) (ls.length + 1) 0 rev))
        (cfg (.readCount false) (cvqcPrivate2_live (encLayer l ++ tail) ls.length 0 rev)) 1 := by
      simpa [cvqcPrivate2_onCount] using hPop
    have hLayer := cvqcPrivate2_layerRun l tail ls.length rev
    have hTail := ih ((l.flatMap encInstr).reverse ++ rev)
    have hRun := thenRun (thenRun hPop' hLayer) hTail
    simp only [List.flatMap_cons, List.reverse_append, List.length_append, List.append_assoc,
      List.length_cons, List.flatten_cons, flattenCode, List.flatMap_append]
    exact weaken hRun (by omega)

private def cvqcPrivate2_initial (input : Str) : cvqcPrivate2_Config := cfg (.readCount true) (cvqcPrivate2_live input 0 0 [])

private def cvqcPrivate2_final (out : Str) : cvqcPrivate2_Config := ⟨none, none, cvqcPrivate2_store [] [] [] [] out⟩

private def cvqcPrivate2_finishRun (rev : Str) :
    cvqcPrivate2_Run (cfg .finish (cvqcPrivate2_live [] 0 0 rev)) (cvqcPrivate2_final rev.reverse) (rev.length + 1) := by
  let S := cvqcPrivate2_live [] 0 0 rev
  have h := transferExecution cvqcPrivate2_program cvqcPrivate2_Stack.reversed cvqcPrivate2_Stack.output .finish .halt rfl (by decide) S
  have hEnd : Function.update (Function.update S .reversed []) .output ((S .reversed).reverse ++ S .output) =
      cvqcPrivate2_store [] [] [] [] rev.reverse := by
    funext k
    cases k <;> simp [S, cvqcPrivate2_live, cvqcPrivate2_store, unary]
  rwa [hEnd] at h

private theorem cvqcPrivate2_instr_count_le {n : ℕ} (gates : List (Instr n)) :
    gates.length ≤ (gates.flatMap encInstr).length := by
  induction gates with
  | nil => simp
  | cons g gs ih =>
    have hPos : 1 ≤ (encInstr g).length := by cases g <;> simp [encInstr, encNat]
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

private theorem cvqcPrivate2_flat_code_le {n : ℕ} (layers : Layered n) :
    (flattenCode layers).length ≤ (layers.flatMap encLayer).length := by
  induction layers with
  | nil => simp [flattenCode]
  | cons l ls ih =>
    have hLayer : (l.flatMap encInstr).length ≤ (encLayer l).length := by simp [cvqcPrivate2_encLayer_eq]
    simp only [flattenCode, List.flatten_cons, List.flatMap_cons, List.flatMap_append,
      List.length_append] at ih ⊢
    omega

private def cvqcPrivate2_compileRun {n : ℕ} (layers : Layered n) :
    cvqcPrivate2_Run (cvqcPrivate2_initial (encCirc layers)) (cvqcPrivate2_final (flattenCode layers)) (6 * ((encCirc layers).length + 1)) := by
  let payload := layers.flatMap encLayer
  let rev := (flattenCode layers).reverse
  have hRead := cvqcPrivate2_countRun true layers.length payload 0 0 []
  have hStart : cvqcPrivate2_Run (cvqcPrivate2_initial (encCirc layers)) (cfg (.next true) (cvqcPrivate2_live payload layers.length 0 []))
      (layers.length + 1) := by
    simpa [cvqcPrivate2_initial, cvqcPrivate2_encCirc_eq, payload] using hRead
  have hLayer := cvqcPrivate2_layerListRun layers [] []
  simp only [List.append_nil] at hLayer
  have h := thenRun (thenRun hStart hLayer) (cvqcPrivate2_finishRun rev)
  have hOut : rev.reverse = flattenCode layers := List.reverse_reverse _
  rw [hOut] at h
  have hLength : (encCirc layers).length = layers.length + 1 + payload.length := by
    rw [cvqcPrivate2_encCirc_eq, List.length_append, cvqcPrivate2_unary_field_length]
  have hFlat : (flattenCode layers).length ≤ payload.length := cvqcPrivate2_flat_code_le layers
  have hGates : layers.flatten.length ≤ (flattenCode layers).length := cvqcPrivate2_instr_count_le _
  apply weaken h
  simp only [rev, List.length_reverse, hLength]
  dsimp [payload] at hFlat ⊢
  omega

private theorem cvqcPrivate2_clockRun {a b : cvqcPrivate2_Config} {T : ℕ} (h : cvqcPrivate2_Run a b T)
    (hStart : a.l.isSome = true) (hStop : b.l = none) :
    ∃ t ≤ T, (flip bind (TM2.step cvqcPrivate2_program))^[t + 1] (some a) = some b := by
  have hPos : h.steps ≠ 0 := by
    intro ht
    have e := h.evals_in_steps
    rw [ht] at e
    have hab : a = b := Option.some.inj e
    simp [hab, hStop] at hStart
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
  have e := h.evals_in_steps
  rw [ht] at e
  exact ⟨t, by have := h.steps_le_m; omega, e⟩

/-- Parsing a published layered circuit encoding and emitting its bare gate records
is computable in polynomial time, uniformly across register widths. -/
theorem flattenCode_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n : ℕ) (layers : Layered n), f (encCirc layers) = flattenCode layers := by
  let I := (n : ℕ) × Layered n
  let inp (p : I) := encCirc p.2
  let out (p : I) := flattenCode p.2
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 6) ^ 2, ∃ cf : cvqcPrivate2_Config,
        (flip bind (TM2.step cvqcPrivate2_program))^[t + 1] (some (cvqcPrivate2_initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hCap : 6 * (L + 1) ≤ (L + 6) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨t, ht, hr⟩ := cvqcPrivate2_clockRun (weaken (cvqcPrivate2_compileRun p.2) hCap) rfl rfl
    exact ⟨t, ht, cvqcPrivate2_final (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate2_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate2_program (.readCount true) 6 2 none
    (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate2_Stack => ([] : Str)) .input (inp p) =
          cvqcPrivate2_live (inp p) 0 0 [] := by funext k; cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate2_initial, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n layers => hs ⟨n, layers⟩⟩

/-- Extract and flatten the gate records of a published target-circuit description. -/
theorem flattenTarget_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ C : TargetCircuit, f C.encode = flattenCode C.circ := by
  obtain ⟨readCircuit, hRead, hReadSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨flatten, hFlatten, hFlattenSpec⟩ := flattenCode_polytime
  refine ⟨flatten ∘ readCircuit, hFlatten.comp hRead, fun C => ?_⟩
  have hEncode : C.encode =
      tup [unary C.n] ++ selfDelim (encCirc C.circ) ++ tup [wireList C.outW] := by
    simp [TargetCircuit.encode, tup, List.append_assoc]
  change flatten (readCircuit C.encode) = _
  rw [hEncode, hReadSpec [unary C.n] rfl, hFlattenSpec C.n]

/-- Extract and flatten gate records directly from the verifier's common input. -/
theorem flattenCommonInput_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = flattenCode C.circ := by
  obtain ⟨readTarget, hRead, hReadSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨flatten, hFlatten, hFlattenSpec⟩ := flattenTarget_polytime
  refine ⟨flatten ∘ readTarget, hFlatten.comp hRead, fun lam C => ?_⟩
  have hEncode : commonInput lam C = tup [unary lam] ++ selfDelim C.encode ++ [] := by
    simp [commonInput, tup]
  change flatten (readTarget (commonInput lam C)) = _
  rw [hEncode, hReadSpec [unary lam] rfl, hFlattenSpec C]

end QSampVerif.CircuitCodeParser

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeProgramCode


set_option autoImplicit false

namespace QSampVerif.NativeProgramCode

open QAlgorithms QAlgorithms.Complexity
open NativeProgrammableReadout (address address_injective)

def opcode {n : ℕ} : Instr n → Fin 5
  | .h _ => 0
  | .s _ => 1
  | .t _ => 2
  | .x _ => 3
  | .cnot _ _ _ => 4

def firstWire {n : ℕ} : Instr n → Fin n
  | .h i | .s i | .t i | .x i | .cnot i _ _ => i

def secondWire {n : ℕ} : Instr n → Option (Fin n)
  | .cnot _ j _ => some j
  | _ => none

private def cvqcPrivate3_signature {n : ℕ} (g : Instr n) : Fin 5 × Fin n × Option (Fin n) :=
  (opcode g, firstWire g, secondWire g)

private theorem cvqcPrivate3_signature_injective (n : ℕ) : Function.Injective (@cvqcPrivate3_signature n) := by
  intro g h he
  have hOp := congrArg Prod.fst he
  have hFirst := congrArg (fun x => x.2.1) he
  have hSecond := congrArg (fun x => x.2.2) he
  cases g <;> cases h <;> simp_all [cvqcPrivate3_signature, opcode, firstWire, secondWire]

/-- Fixed unary-sized record width. Opcode and operands use separate one-hot fields. -/
abbrev recordWidth (n : ℕ) := 5 + (n + n)

/-- An absent instruction is encoded by the all-zero record. -/
def record {n : ℕ} : Option (Instr n) → Fin (recordWidth n) → Bool
  | none => fun _ => false
  | some g => Fin.addCases (address (some (opcode g)))
      (Fin.addCases (address (some (firstWire g))) (address (secondWire g)))

private theorem cvqcPrivate3_record_injective (n : ℕ) : Function.Injective (@record n) := by
  have hSome (g : Instr n) : record (some g) ≠ record none := by
    intro he
    have hBit := congrFun he (Fin.castAdd (n + n) (opcode g))
    simp [record, address] at hBit
  intro g h he
  cases g with
  | none =>
    cases h with
    | none => rfl
    | some h => exact (hSome h he.symm).elim
  | some g =>
    cases h with
    | none => exact (hSome g he).elim
    | some h =>
      have hOp : address (some (opcode g)) = address (some (opcode h)) := by
        funext i
        simpa only [record, Fin.addCases_left] using congrFun he (Fin.castAdd (n + n) i)
      have hFirst : address (some (firstWire g)) = address (some (firstWire h)) := by
        funext i
        simpa only [record, Fin.addCases_right, Fin.addCases_left] using
          congrFun he (Fin.natAdd 5 (Fin.castAdd n i))
      have hSecond : address (secondWire g) = address (secondWire h) := by
        funext i
        simpa only [record, Fin.addCases_right] using congrFun he (Fin.natAdd 5 (Fin.natAdd n i))
      apply congrArg some
      apply cvqcPrivate3_signature_injective n
      exact Prod.ext (Option.some.inj (address_injective _ hOp))
        (Prod.ext (Option.some.inj (address_injective _ hFirst)) (address_injective _ hSecond))

def cnotCandidate {n : ℕ} (i j : Fin n) : Option (Instr n) :=
  if h : i ≠ j then some (.cnot i j h) else none

def localCandidates {n : ℕ} (i : Fin n) : List (Instr n) :=
  [.h i, .s i, .t i, .x i] ++ (List.finRange n).filterMap (cnotCandidate i)

/-- Enumerate the gate choices in wire order, with fixed opcode order on each wire. -/
def candidates (n : ℕ) : List (Instr n) :=
  (List.finRange n).flatMap localCandidates

private theorem cvqcPrivate3_cnot_key {n : ℕ} {i j : Fin n} {g : Instr n} (h : cnotCandidate i j = some g) :
    firstWire g = i ∧ secondWire g = some j := by
  unfold cnotCandidate at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h

private theorem cvqcPrivate3_local_first {n : ℕ} {i : Fin n} {g : Instr n} (hg : g ∈ localCandidates i) :
    firstWire g = i := by
  rcases List.mem_append.mp hg with hHead | hCnot
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hHead
    rcases hHead with rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨j, _, hJ⟩ := List.mem_filterMap.mp hCnot
    exact (cvqcPrivate3_cnot_key hJ).1

private theorem cvqcPrivate3_local_nodup {n : ℕ} (i : Fin n) : (localCandidates i).Nodup := by
  unfold localCandidates
  rw [List.nodup_append]
  refine ⟨by simp, (List.nodup_finRange n).filterMap ?_, ?_⟩
  · intro j k g hj hk
    exact Option.some.inj ((cvqcPrivate3_cnot_key (Option.mem_def.mp hj)).2.symm.trans (cvqcPrivate3_cnot_key (Option.mem_def.mp hk)).2)
  · intro a ha b hb hab
    subst b
    obtain ⟨j, _, hJ⟩ := List.mem_filterMap.mp hb
    have hSecond := (cvqcPrivate3_cnot_key hJ).2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> cases hSecond

private theorem cvqcPrivate3_candidate_nodup (n : ℕ) : (candidates n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => cvqcPrivate3_local_nodup i, ?_⟩
  apply (List.nodup_finRange n).imp
  intro i j hij
  exact fun g hi hj => hij ((cvqcPrivate3_local_first hi).symm.trans (cvqcPrivate3_local_first hj))

private theorem cvqcPrivate3_candidate_mem {n : ℕ} (g : Instr n) : g ∈ candidates n := by
  apply List.mem_flatMap.mpr
  refine ⟨firstWire g, List.mem_finRange _, ?_⟩
  cases g with
  | h i | s i | t i | x i => simp [localCandidates, firstWire]
  | cnot i j h =>
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
    simp [cnotCandidate, firstWire, h]

private theorem cvqcPrivate3_candidate_count (n : ℕ) : (candidates n).length ≤ 5 * n * (n + 1) := by
  have localLen (i : Fin n) : (localCandidates i).length ≤ 4 + n := by
    unfold localCandidates
    rw [List.length_append]
    exact Nat.add_le_add_left ((List.length_filterMap_le _ _).trans_eq List.length_finRange) _
  have hBound (xs : List (Fin n)) : (xs.flatMap localCandidates).length ≤ xs.length * (4 + n) := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add (localLen i) ih).trans_eq (Nat.add_comm _ _)
  have h := hBound (List.finRange n)
  rw [List.length_finRange] at h
  exact h.trans (by rw [Nat.mul_comm 5 n, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))

/-- A single instruction slot in the padded native program. -/
def slotCode {n : ℕ} (word : List (Instr n)) (slots : ℕ) (s : Fin slots) : Fin (recordWidth n) → Bool :=
  record word[s.val]?

def row {n slots : ℕ} (s : Fin slots) (g : Instr n) :
    NativeProgramInterpreter.Row n slots (recordWidth n) :=
  ⟨s, record (some g), g⟩

def table (n slots : ℕ) : List (NativeProgramInterpreter.Row n slots (recordWidth n)) :=
  (List.finRange slots).flatMap (fun s => (candidates n).map (row s))

abbrev width (n slots : ℕ) := NativeProgramInterpreter.width n slots (recordWidth n)

/-- The same circuit executes every bounded native program whose records are
placed into the slot registers. -/
def circuit (n slots : ℕ) : Layered (width n slots) :=
  NativeProgramInterpreter.circuit (table n slots)

private theorem cvqcPrivate3_filterMap_code {α : Type} [DecidableEq α] (xs : List α) (g : α) :
    xs.filterMap (fun a => if g = a then some a else none) = xs.filter (· = g) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases h : g = a
    · subst a
      simp [ih]
    · simp [h, Ne.symm h, ih]

private theorem cvqcPrivate3_decode_slot {n slots : ℕ} (code : Fin slots → Option (Instr n)) (s : Fin slots) :
    ((candidates n).map (row s)).filterMap
      (fun r => if record (code r.slot) = r.code then some r.gate else none) = (code s).toList := by
  classical
  rw [List.filterMap_map]
  have h : ((candidates n).filterMap (fun g => if record (code s) = record (some g) then some g else none)) =
      ((candidates n).filterMap (fun g => if code s = some g then some g else none)) := by
    apply List.filterMap_congr
    intro g _
    simp only [(cvqcPrivate3_record_injective n).eq_iff]
  change ((candidates n).filterMap (fun g => if record (code s) = record (some g) then some g else none)) = _
  rw [h]
  cases he : code s with
  | none => simp
  | some g =>
    simp only [Option.some.injEq, Option.toList_some]
    rw [cvqcPrivate3_filterMap_code, List.filter_eq, List.count_eq_one_of_mem (cvqcPrivate3_candidate_nodup n) (cvqcPrivate3_candidate_mem g)]
    rfl

private theorem cvqcPrivate3_decode_table {n slots : ℕ} (code : Fin slots → Option (Instr n)) :
    NativeProgramInterpreter.decodedWord (table n slots) (record ∘ code) = (List.finRange slots).filterMap code := by
  unfold NativeProgramInterpreter.decodedWord table
  rw [List.filterMap_flatMap]
  have h : ((List.finRange slots).flatMap fun s => ((candidates n).map (row s)).filterMap
        (fun r => if (record ∘ code) r.slot = r.code then some r.gate else none)) =
      (List.finRange slots).flatMap fun s => (code s).toList :=
    List.flatMap_congr (fun s _ => cvqcPrivate3_decode_slot code s)
  rw [h]
  have hList (xs : List (Fin slots)) : (xs.flatMap (fun s => (code s).toList)) = xs.filterMap code := by
    induction xs with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.flatMap_cons, List.filterMap_cons, ih]
      cases code s <;> rfl
  exact hList _

private theorem cvqcPrivate3_filter_slots {α : Type} (word : List α) (slots : ℕ) :
    ((List.finRange slots).filterMap fun s => word[s.val]?) = word.take slots := by
  induction slots generalizing word with
  | zero => rfl
  | succ slots ih =>
    cases word with
    | nil => simp
    | cons g gs => simp [List.finRange_succ, List.filterMap_map, ih]

/-- Any bounded native gate word is executed on the data fiber specified by the
padded program records; zero padding has no effect. -/
theorem run_word {n slots : ℕ} (word : List (Instr n)) (hLen : word.length ≤ slots)
    (ψ : QState (width n slots))
    (hψ : ∀ x, NativeProgramInterpreter.dirty (n := n) (slots := slots) (bits := recordWidth n) x → ψ x = 0)
    (x : Qubits (width n slots))
    (hx : ¬NativeProgramInterpreter.dirty (n := n) (slots := slots) (bits := recordWidth n) x)
    (hCode : ∀ s, NativeProgramInterpreter.readRecord (n := n) x s = slotCode word slots s) :
    runLayered (circuit n slots) ψ x =
      runLayer word (fun y => ψ (Steane.replaceBits (NativeProgramInterpreter.dataWire n slots (recordWidth n)) x y))
        (x ∘ NativeProgramInterpreter.dataWire n slots (recordWidth n)) := by
  rw [circuit, NativeProgramInterpreter.run_circuit _ ψ hψ x hx]
  have hProgram : NativeProgramInterpreter.readRecord (n := n) x = record ∘ (fun s : Fin slots => word[s.val]?) :=
    funext hCode
  rw [hProgram, cvqcPrivate3_decode_table, cvqcPrivate3_filter_slots, List.take_of_length_le hLen]

theorem circuit_valid (n slots : ℕ) : ∀ l ∈ circuit n slots, LayerOk l :=
  NativeProgramInterpreter.circuit_valid _

theorem circuit_numInstr_le (n slots : ℕ) :
    numInstr (circuit n slots) ≤ (slots * (5 * n * (n + 1))) *
      (2 * (2 + 35 * (126 * (recordWidth n + 1) + 92)) + 75) := by
  have ht (l : List (Fin slots)) : (l.flatMap fun s => (candidates n).map (row s)).length =
      l.length * (candidates n).length := by
    induction l with
    | nil => simp
    | cons s ss ih => simp [ih, Nat.add_mul, Nat.add_comm]
  have hLen : (table n slots).length ≤ slots * (5 * n * (n + 1)) := by
    unfold table
    rw [ht, List.length_finRange]
    exact Nat.mul_le_mul_left _ (cvqcPrivate3_candidate_count n)
  exact (NativeProgramInterpreter.circuit_numInstr_le (table n slots)).trans (Nat.mul_le_mul_right _ hLen)

end QSampVerif.NativeProgramCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationTrapZero


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms Steane CSS

private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2

/-- The three plaintext blocks, ordered as data, zero traps, and plus traps. -/
def trapBlock {n : ℕ} (x : cvqcPrivate4_Word (3 * n)) (part : Fin 3) : cvqcPrivate4_Word n :=
  fun j => x (finProdFinEquiv (part, j))

def trapJoin {n : ℕ} (x : Fin 3 → cvqcPrivate4_Word n) : cvqcPrivate4_Word (3 * n) :=
  fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp] theorem trapBlock_trapJoin {n : ℕ} (x : Fin 3 → cvqcPrivate4_Word n) (part : Fin 3) :
    trapBlock (trapJoin x) part = x part := by
  funext j
  simp [trapBlock, trapJoin]

theorem trap_dotProduct {n : ℕ} (x y : cvqcPrivate4_Word (3 * n)) :
    x ⬝ᵥ y = trapBlock x 0 ⬝ᵥ trapBlock y 0 + trapBlock x 1 ⬝ᵥ trapBlock y 1 +
      trapBlock x 2 ⬝ᵥ trapBlock y 2 := by
  unfold dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 3 × Fin n ≃ _) (fun j => x j * y j),
    Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

/-- Support of the plaintext trap encoding of the logical zero ancilla. -/
def trapZeroSpace (v : ℕ) : AddSubgroup (cvqcPrivate4_Word (3 * 7 ^ v)) where
  carrier := {x | trapBlock x 0 ∈ checks v ∧ trapBlock x 1 = 0}
  zero_mem' := ⟨(checks v).zero_mem, rfl⟩
  add_mem' := by
    intro x y hx hy
    change trapBlock x 0 ∈ checks v ∧ trapBlock x 1 = 0 at hx
    change trapBlock y 0 ∈ checks v ∧ trapBlock y 1 = 0 at hy
    change trapBlock x 0 + trapBlock y 0 ∈ checks v ∧ trapBlock x 1 + trapBlock y 1 = 0
    exact ⟨(checks v).add_mem hx.1 hy.1, by rw [hx.2, hy.2, zero_add]⟩
  neg_mem' := by
    intro x hx
    change trapBlock x 0 ∈ checks v ∧ trapBlock x 1 = 0 at hx
    change -trapBlock x 0 ∈ checks v ∧ -trapBlock x 1 = 0
    exact ⟨(checks v).neg_mem hx.1, by rw [hx.2, neg_zero]⟩

/-- Amplitude of the plus trap tensor product on its computational basis. -/
noncomputable def plusTrapAmplitude (n : ℕ) : ℂ := ((Real.sqrt 2)⁻¹ : ℝ) ^ n

/-- The plaintext zero ancilla, as the tensor product of the existing encoded logical zero,
the computational zero traps, and the Hadamard plus traps. -/
noncomputable def trapZeroAmplitudes (v : ℕ) (x : cvqcPrivate4_Word (3 * 7 ^ v)) : ℂ :=
  (logicalState v false).ofLp (bitsOfZMod (trapBlock x 0)) *
    (if trapBlock x 1 = 0 then 1 else 0) * plusTrapAmplitude (7 ^ v)

private theorem cvqcPrivate4_parity_false_iff {n : ℕ} (x : cvqcPrivate4_Word n) :
    logicalParity x = false ↔ (∑ j, x j) = 0 := by
  change decide ((∑ j, x j) = 1) = false ↔ (∑ j, x j) = 0
  obtain h | h := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (∑ j, x j)
  all_goals simp [h]

private theorem cvqcPrivate4_logicalZero_amplitude (v : ℕ) (x : cvqcPrivate4_Word (7 ^ v)) :
    (logicalState v false).ofLp (bitsOfZMod x) =
      open Classical in if x ∈ checks v then logicalNormalization v else 0 := by
  classical
  rw [logicalState_amplitude]
  have h : (x ∈ binDual (checks v) ∧ logicalParity x = false) ↔ x ∈ checks v := by
    rw [cvqcPrivate4_parity_false_iff, Steane.mem_checks_iff]
  exact if_congr h rfl rfl

theorem trapZeroAmplitudes_css (v : ℕ) :
    trapZeroAmplitudes v =
      cssAmplitudes (trapZeroSpace v) (logicalNormalization v * plusTrapAmplitude (7 ^ v)) := by
  classical
  funext x
  unfold trapZeroAmplitudes cssAmplitudes
  rw [cvqcPrivate4_logicalZero_amplitude]
  have hSpace : x ∈ trapZeroSpace v ↔ trapBlock x 0 ∈ checks v ∧ trapBlock x 1 = 0 := Iff.rfl
  rw [if_congr hSpace rfl rfl]
  by_cases h₀ : trapBlock x 0 ∈ checks v <;> by_cases h₁ : trapBlock x 1 = 0 <;> simp [h₀, h₁]

theorem strictDec_steane (v : ℕ) (x : cvqcPrivate4_Word (7 ^ v)) :
    strictDecZ (checks v) x =
      open Classical in if x ∈ binDual (checks v) then some (logicalParity x) else none := by
  classical
  unfold strictDecZ
  by_cases h : x ∈ binDual (checks v)
  · have h' : ∀ w ∈ checks v, w ⬝ᵥ x = 0 := h
    rw [if_pos h, if_pos h']
    change some (decide ((fun _ => (1 : ZMod 2)) ⬝ᵥ x = 1)) = some (decide ((∑ j, x j) = 1))
    simp [dotProduct]
  · have h' : ¬ ∀ w ∈ checks v, w ⬝ᵥ x = 0 := h
    rw [if_neg h, if_neg h']

/-- The unpermuted, unpadded Section 7 check for a zero-state block measured in Z. -/
def trapZeroAcceptZ (v : ℕ) (x : cvqcPrivate4_Word (3 * 7 ^ v)) : Prop :=
  trapBlock x 1 = 0 ∧ strictDecZ (checks v) (trapBlock x 0) = some false

/-- The complementary X check has no logical outcome restriction. -/
def trapZeroAcceptX (v : ℕ) (x : cvqcPrivate4_Word (3 * 7 ^ v)) : Prop :=
  trapBlock x 2 = 0 ∧ ∃ b, strictDecX (checks v) (trapBlock x 0) = some b

theorem trapZeroAcceptZ_iff (v : ℕ) (x : cvqcPrivate4_Word (3 * 7 ^ v)) :
    trapZeroAcceptZ v x ↔ x ∈ trapZeroSpace v := by
  classical
  unfold trapZeroAcceptZ
  change _ ↔ trapBlock x 0 ∈ checks v ∧ trapBlock x 1 = 0
  rw [strictDec_steane, Steane.mem_checks_iff v (trapBlock x 0), ← cvqcPrivate4_parity_false_iff]
  by_cases h : trapBlock x 0 ∈ binDual (checks v) <;> simp [h, and_comm]

private theorem cvqcPrivate4_trapZeroAcceptX_decoded (v : ℕ) (x : cvqcPrivate4_Word (3 * 7 ^ v)) :
    trapZeroAcceptX v x ↔ trapBlock x 2 = 0 ∧ trapBlock x 0 ∈ binDual (checks v) := by
  classical
  unfold trapZeroAcceptX
  change (_ ∧ ∃ b, strictDecZ (checks v) (trapBlock x 0) = some b) ↔ _
  rw [strictDec_steane]
  by_cases h : trapBlock x 0 ∈ binDual (checks v) <;> simp [h]

theorem trapZeroAcceptX_iff (v : ℕ) (x : cvqcPrivate4_Word (3 * 7 ^ v)) :
    trapZeroAcceptX v x ↔ x ∈ cssPhaseStabilizers (trapZeroSpace v) := by
  rw [cvqcPrivate4_trapZeroAcceptX_decoded]
  change (_ ∧ _) ↔ ∀ y ∈ trapZeroSpace v, x ⬝ᵥ y = 0
  constructor
  · rintro ⟨hx₂, hx₀⟩ y hy
    change trapBlock y 0 ∈ checks v ∧ trapBlock y 1 = 0 at hy
    rw [trap_dotProduct, hx₂, hy.2, dotProduct_zero, zero_dotProduct, add_zero, add_zero, dotProduct_comm]
    exact hx₀ _ hy.1
  · intro h
    constructor
    · funext j
      let e : cvqcPrivate4_Word (7 ^ v) := Pi.single j 1
      let y := trapJoin (![0, 0, e] : Fin 3 → cvqcPrivate4_Word (7 ^ v))
      have hy : y ∈ trapZeroSpace v := by
        change trapBlock y 0 ∈ checks v ∧ trapBlock y 1 = 0
        simp [y]
      have he := h y hy
      rw [trap_dotProduct] at he
      simpa [y, e, dotProduct_single] using he
    · intro u hu
      let y := trapJoin (![u, 0, 0] : Fin 3 → cvqcPrivate4_Word (7 ^ v))
      have hy : y ∈ trapZeroSpace v := by
        change trapBlock y 0 ∈ checks v ∧ trapBlock y 1 = 0
        simp [y, hu]
      have he := h y hy
      rw [trap_dotProduct] at he
      simpa [y, dotProduct_comm] using he

/-- Pull a permuted physical basis label back to the three ordered plaintext blocks. -/
def trapUnpermute {n : ℕ} (π : Equiv.Perm (Fin n)) : cvqcPrivate4_Word n ≃+ cvqcPrivate4_Word n where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv x := by funext j; simp [Function.comp_def]
  right_inv x := by funext j; simp [Function.comp_def]
  map_add' _ _ := rfl

theorem dotProduct_trapUnpermute {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : cvqcPrivate4_Word n) :
    trapUnpermute π x ⬝ᵥ trapUnpermute π y = x ⬝ᵥ y := by
  exact Equiv.sum_comp π (fun j => x j * y j)

theorem phaseStabilizers_unpermute {n : ℕ} (V : AddSubgroup (cvqcPrivate4_Word n))
    (π : Equiv.Perm (Fin n)) (x : cvqcPrivate4_Word n) :
    x ∈ cssPhaseStabilizers (V.comap (trapUnpermute π).toAddMonoidHom) ↔
      trapUnpermute π x ∈ cssPhaseStabilizers V := by
  change (∀ y, trapUnpermute π y ∈ V → x ⬝ᵥ y = 0) ↔
    ∀ y ∈ V, trapUnpermute π x ⬝ᵥ y = 0
  constructor
  · intro h y hy
    obtain ⟨u, rfl⟩ := (trapUnpermute π).surjective y
    rw [dotProduct_trapUnpermute]
    exact h u hy
  · intro h y hy
    rw [← dotProduct_trapUnpermute π]
    exact h _ hy

/-- The ideal support after applying the common trap permutation. -/
def trapZeroPlaintextSpace (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) : AddSubgroup (cvqcPrivate4_Word (3 * 7 ^ v)) :=
  (trapZeroSpace v).comap (trapUnpermute π).toAddMonoidHom

/-- The logical zero with both trap sets, permuted before application of the Pauli pad. -/
noncomputable def trapZeroPlaintextAmplitudes (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) :
    cvqcPrivate4_Word (3 * 7 ^ v) → ℂ :=
  trapZeroAmplitudes v ∘ trapUnpermute π

theorem trapZeroPlaintextAmplitudes_css (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) :
    trapZeroPlaintextAmplitudes v π =
      cssAmplitudes (trapZeroPlaintextSpace v π) (logicalNormalization v * plusTrapAmplitude (7 ^ v)) := by
  classical
  funext x
  unfold trapZeroPlaintextAmplitudes
  rw [Function.comp_apply, trapZeroAmplitudes_css]
  unfold cssAmplitudes
  exact if_congr Iff.rfl rfl rfl

theorem trapZeroPlaintextAcceptZ_iff (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) (x : cvqcPrivate4_Word (3 * 7 ^ v)) :
    trapZeroAcceptZ v (trapUnpermute π x) ↔ x ∈ trapZeroPlaintextSpace v π :=
  trapZeroAcceptZ_iff v (trapUnpermute π x)

theorem trapZeroPlaintextAcceptX_iff (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) (x : cvqcPrivate4_Word (3 * 7 ^ v)) :
    trapZeroAcceptX v (trapUnpermute π x) ↔ x ∈ cssPhaseStabilizers (trapZeroPlaintextSpace v π) :=
  (trapZeroAcceptX_iff v (trapUnpermute π x)).trans (phaseStabilizers_unpermute (trapZeroSpace v) π x).symm

/-- The aligned physical CNOTs preserve four honest plaintext trap-encoded zeros. -/
theorem trapZeroPlaintext_ideal_transversal (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v)))
    (x : Fin 4 → cvqcPrivate4_Word (3 * 7 ^ v)) :
    (∏ j : Fin 4, trapZeroPlaintextAmplitudes v π (transversalBackward x j)) =
      ∏ j : Fin 4, trapZeroPlaintextAmplitudes v π (x j) := by
  simp only [trapZeroPlaintextAmplitudes_css]
  exact fourCSS_ideal_transversalBackward _ _ x

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationTrapPairs


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms Steane CSS

private abbrev cvqcPrivate5_Word (n : ℕ) := Fin n → ZMod 2

private def cvqcPrivate5_parityValue {n : ℕ} (x : cvqcPrivate5_Word n) : ZMod 2 := ∑ j, x j

@[simp] private theorem cvqcPrivate5_parityValue_add {n : ℕ} (x y : cvqcPrivate5_Word n) :
    cvqcPrivate5_parityValue (x + y) = cvqcPrivate5_parityValue x + cvqcPrivate5_parityValue y := by
  simp [cvqcPrivate5_parityValue, Finset.sum_add_distrib]

@[simp] private theorem cvqcPrivate5_parityValue_neg {n : ℕ} (x : cvqcPrivate5_Word n) : cvqcPrivate5_parityValue (-x) = -cvqcPrivate5_parityValue x := by
  simp [cvqcPrivate5_parityValue]

private theorem cvqcPrivate5_add_self_bit (b : ZMod 2) : b + b = 0 := (by decide : ∀ c : ZMod 2, c + c = 0) b

/-- Two Steane data blocks have a common decoded Bell label. -/
def eprDataSpace (v : ℕ) : AddSubgroup (cvqcPrivate5_Word (7 ^ v) × cvqcPrivate5_Word (7 ^ v)) where
  carrier := {x | x.1 ∈ binDual (checks v) ∧ x.2 ∈ binDual (checks v) ∧ cvqcPrivate5_parityValue x.1 = cvqcPrivate5_parityValue x.2}
  zero_mem' := ⟨(binDual (checks v)).zero_mem, (binDual (checks v)).zero_mem, rfl⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨hx₁, hx₂, hxP⟩ := hx
    obtain ⟨hy₁, hy₂, hyP⟩ := hy
    exact ⟨(binDual (checks v)).add_mem hx₁ hy₁, (binDual (checks v)).add_mem hx₂ hy₂, by
      change cvqcPrivate5_parityValue (x.1 + y.1) = cvqcPrivate5_parityValue (x.2 + y.2)
      simp [hxP, hyP]⟩
  neg_mem' := by
    intro x hx
    obtain ⟨hx₁, hx₂, hxP⟩ := hx
    exact ⟨(binDual (checks v)).neg_mem hx₁, (binDual (checks v)).neg_mem hx₂, by
      change cvqcPrivate5_parityValue (-x.1) = cvqcPrivate5_parityValue (-x.2)
      simp [hxP]⟩

@[simp] private theorem cvqcPrivate5_zero_pair_mem_eprDataSpace (v : ℕ) :
    ((0, 0) : cvqcPrivate5_Word (7 ^ v) × cvqcPrivate5_Word (7 ^ v)) ∈ eprDataSpace v :=
  (eprDataSpace v).zero_mem

private theorem cvqcPrivate5_eprDataSpace_add_mem_checks (v : ℕ) (x : cvqcPrivate5_Word (7 ^ v) × cvqcPrivate5_Word (7 ^ v))
    (hx : x ∈ eprDataSpace v) : x.1 + x.2 ∈ checks v := by
  obtain ⟨hx₁, hx₂, hxP⟩ := hx
  apply (mem_checks_iff v _).mpr
  refine ⟨(binDual (checks v)).add_mem hx₁ hx₂, ?_⟩
  change cvqcPrivate5_parityValue (x.1 + x.2) = 0
  rw [cvqcPrivate5_parityValue_add, hxP, cvqcPrivate5_add_self_bit]

/-- The Steane data support of a logical EPR pair is its own binary orthogonal space.
This gives the same decoded parity check in the Z and X bases. -/
theorem eprDataSpace_dual_iff (v : ℕ) (x : cvqcPrivate5_Word (7 ^ v) × cvqcPrivate5_Word (7 ^ v)) :
    (∀ y ∈ eprDataSpace v, x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2 = 0) ↔ x ∈ eprDataSpace v := by
  constructor
  · intro h
    have h₁ : x.1 ∈ binDual (checks v) := by
      intro u hu
      have hU : (u, 0) ∈ eprDataSpace v := by
        refine ⟨checks_le_binDual v hu, (binDual (checks v)).zero_mem, ?_⟩
        have hParity := ((mem_checks_iff v u).mp hu).2
        simp [cvqcPrivate5_parityValue, hParity]
      simpa [dotProduct_comm] using h (u, 0) hU
    have h₂ : x.2 ∈ binDual (checks v) := by
      intro u hu
      have hU : (0, u) ∈ eprDataSpace v := by
        refine ⟨(binDual (checks v)).zero_mem, checks_le_binDual v hu, ?_⟩
        have hParity := ((mem_checks_iff v u).mp hu).2
        simp [cvqcPrivate5_parityValue, hParity]
      simpa [dotProduct_comm] using h (0, u) hU
    let oneWord : cvqcPrivate5_Word (7 ^ v) := fun _ => 1
    have hOnes : oneWord ∈ binDual (checks v) := (allOnes_is_logical v).1
    have he := h (oneWord, oneWord) ⟨hOnes, hOnes, rfl⟩
    have he' : cvqcPrivate5_parityValue x.1 + cvqcPrivate5_parityValue x.2 = 0 := by simpa [dotProduct, oneWord, cvqcPrivate5_parityValue] using he
    exact ⟨h₁, h₂, (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ he'⟩
  · intro hx y hy
    have hX := cvqcPrivate5_eprDataSpace_add_mem_checks v x hx
    have hY := cvqcPrivate5_eprDataSpace_add_mem_checks v y hy
    obtain ⟨hx₁, _, _⟩ := hx
    obtain ⟨_, hy₂, _⟩ := hy
    have hFirst : x.1 ⬝ᵥ (y.1 + y.2) = 0 := by rw [dotProduct_comm]; exact hx₁ _ hY
    have hSecond : (x.1 + x.2) ⬝ᵥ y.2 = 0 := hy₂ _ hX
    rw [dotProduct_add] at hFirst
    rw [add_dotProduct] at hSecond
    linear_combination (norm := ring_nf) hFirst + hSecond
    simp [show (2 : ZMod 2) = 0 by decide]

/-- The two logical halves of a magic-state pair. -/
def pairBlock {n : ℕ} (x : cvqcPrivate5_Word (2 * n)) (part : Fin 2) : cvqcPrivate5_Word n :=
  fun j => x (finProdFinEquiv (part, j))

def pairJoin {n : ℕ} (x : Fin 2 → cvqcPrivate5_Word n) : cvqcPrivate5_Word (2 * n) :=
  fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp] theorem pairBlock_pairJoin {n : ℕ} (x : Fin 2 → cvqcPrivate5_Word n) (part : Fin 2) :
    pairBlock (pairJoin x) part = x part := by
  funext j
  simp [pairBlock, pairJoin]

theorem pair_dotProduct {n : ℕ} (x y : cvqcPrivate5_Word (2 * n)) :
    x ⬝ᵥ y = pairBlock x 0 ⬝ᵥ pairBlock y 0 + pairBlock x 1 ⬝ᵥ pairBlock y 1 := by
  unfold dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin n ≃ _) (fun j => x j * y j),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

private def cvqcPrivate5_pairData {n : ℕ} : cvqcPrivate5_Word (2 * (3 * n)) →+ cvqcPrivate5_Word n × cvqcPrivate5_Word n where
  toFun x := (trapBlock (pairBlock x 0) 0, trapBlock (pairBlock x 1) 0)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] private theorem cvqcPrivate5_pairData_apply {n : ℕ} (x : cvqcPrivate5_Word (2 * (3 * n))) :
    cvqcPrivate5_pairData x = (trapBlock (pairBlock x 0) 0, trapBlock (pairBlock x 1) 0) := rfl

@[simp] private theorem cvqcPrivate5_trapBlock_zero {n : ℕ} (j : Fin 3) : trapBlock (0 : cvqcPrivate5_Word (3 * n)) j = 0 := rfl

private def cvqcPrivate5_pairTraps {n : ℕ} (first second : Fin 3) : cvqcPrivate5_Word (2 * (3 * n)) →+ cvqcPrivate5_Word n × cvqcPrivate5_Word n where
  toFun x := (trapBlock (pairBlock x 0) first, trapBlock (pairBlock x 1) second)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The framed pair uses the EPR data support and its designated computational zero traps.
Rotating all second-half physical qubits exchanges the two second-half trap slots. -/
def trapPairSpace (v : ℕ) (secondRotated : Bool) : AddSubgroup (cvqcPrivate5_Word (2 * (3 * 7 ^ v))) :=
  (eprDataSpace v).comap cvqcPrivate5_pairData ⊓ (cvqcPrivate5_pairTraps 1 (if secondRotated then 2 else 1)).ker

private theorem cvqcPrivate5_mem_trapPairSpace (v : ℕ) (secondRotated : Bool) (x : cvqcPrivate5_Word (2 * (3 * 7 ^ v))) :
    x ∈ trapPairSpace v secondRotated ↔
      cvqcPrivate5_pairData x ∈ eprDataSpace v ∧ trapBlock (pairBlock x 0) 1 = 0 ∧
        trapBlock (pairBlock x 1) (if secondRotated then 2 else 1) = 0 := by
  change (cvqcPrivate5_pairData x ∈ eprDataSpace v ∧ (_, _) = (0, 0)) ↔ _
  simp only [Prod.mk.injEq]

/-- In the complementary frame, the paired EPR data condition is retained and the checked
trap slots are exchanged with the unobserved ones. -/
theorem trapPairPhaseStabilizers_iff (v : ℕ) (secondRotated : Bool) (x : cvqcPrivate5_Word (2 * (3 * 7 ^ v))) :
    x ∈ cssPhaseStabilizers (trapPairSpace v secondRotated) ↔
      cvqcPrivate5_pairData x ∈ eprDataSpace v ∧ trapBlock (pairBlock x 0) 2 = 0 ∧
        trapBlock (pairBlock x 1) (if secondRotated then 1 else 2) = 0 := by
  change (∀ y ∈ trapPairSpace v secondRotated, x ⬝ᵥ y = 0) ↔ _
  constructor
  · intro h
    constructor
    · apply (eprDataSpace_dual_iff v (cvqcPrivate5_pairData x)).mp
      intro y hy
      let p := pairJoin (![trapJoin (![y.1, 0, 0] : Fin 3 → cvqcPrivate5_Word (7 ^ v)),
        trapJoin (![y.2, 0, 0] : Fin 3 → cvqcPrivate5_Word (7 ^ v))] : Fin 2 → cvqcPrivate5_Word (3 * 7 ^ v))
      have hMem : p ∈ trapPairSpace v secondRotated := by
        rw [cvqcPrivate5_mem_trapPairSpace]
        cases secondRotated <;> simpa [p] using hy
      have he := h p hMem
      rw [pair_dotProduct, trap_dotProduct (pairBlock x 0), trap_dotProduct (pairBlock x 1)] at he
      simpa [p] using he
    · constructor
      · funext j
        let e : cvqcPrivate5_Word (7 ^ v) := Pi.single j 1
        let p := pairJoin (![trapJoin (![0, 0, e] : Fin 3 → cvqcPrivate5_Word (7 ^ v)), 0] : Fin 2 → cvqcPrivate5_Word (3 * 7 ^ v))
        have hMem : p ∈ trapPairSpace v secondRotated := by
          rw [cvqcPrivate5_mem_trapPairSpace]
          simp [p]
        have he := h p hMem
        rw [pair_dotProduct, trap_dotProduct (pairBlock x 0)] at he
        simpa [p, e, dotProduct_single] using he
      · funext j
        let e : cvqcPrivate5_Word (7 ^ v) := Pi.single j 1
        let p := pairJoin (![0, trapJoin (Function.update (fun _ : Fin 3 => 0)
          (if secondRotated then 1 else 2) e)] : Fin 2 → cvqcPrivate5_Word (3 * 7 ^ v))
        have hMem : p ∈ trapPairSpace v secondRotated := by
          rw [cvqcPrivate5_mem_trapPairSpace]
          cases secondRotated <;> simp [p, Function.update, Fin.isValue]
        have he := h p hMem
        rw [pair_dotProduct, trap_dotProduct (pairBlock x 1)] at he
        cases secondRotated <;> simpa [p, e, Function.update, Fin.isValue, dotProduct_single] using he
  · rintro ⟨hxD, hxFirst, hxSecond⟩ y hy
    obtain ⟨hyD, hyFirst, hySecond⟩ := (cvqcPrivate5_mem_trapPairSpace v secondRotated y).mp hy
    have hData := (eprDataSpace_dual_iff v (cvqcPrivate5_pairData x)).mpr hxD (cvqcPrivate5_pairData y) hyD
    rw [pair_dotProduct, trap_dotProduct (pairBlock x 0), trap_dotProduct (pairBlock x 1)]
    cases secondRotated <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hxSecond hySecond <;>
      simpa only [hxFirst, hxSecond, hyFirst, hySecond, zero_dotProduct, dotProduct_zero,
        zero_add, add_zero, cvqcPrivate5_pairData_apply] using hData

private theorem cvqcPrivate5_logicalParity_match {n : ℕ} (x y : cvqcPrivate5_Word n) :
    logicalParity x = logicalParity y ↔ cvqcPrivate5_parityValue x = cvqcPrivate5_parityValue y := by
  change decide (cvqcPrivate5_parityValue x = 1) = decide (cvqcPrivate5_parityValue y = 1) ↔ _
  have h : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) ↔ a = b := by decide
  exact h _ _

private theorem cvqcPrivate5_strictDecPair_iff (v : ℕ) (d : cvqcPrivate5_Word (7 ^ v) × cvqcPrivate5_Word (7 ^ v)) :
    (∃ b, strictDecZ (checks v) d.1 = some b ∧ strictDecZ (checks v) d.2 = some b) ↔
      d ∈ eprDataSpace v := by
  classical
  simp only [strictDec_steane]
  change _ ↔ d.1 ∈ binDual (checks v) ∧ d.2 ∈ binDual (checks v) ∧ cvqcPrivate5_parityValue d.1 = cvqcPrivate5_parityValue d.2
  by_cases h₁ : d.1 ∈ binDual (checks v) <;> by_cases h₂ : d.2 ∈ binDual (checks v) <;>
    simp [h₁, h₂, cvqcPrivate5_logicalParity_match, eq_comm]

/-- The joint decoder accepts when both logical outcomes are valid and equal, and each
checked trap slot is all-zero. `inX` selects the complementary basis after the frame rotation. -/
def trapPairAccept (v : ℕ) (secondRotated inX : Bool) (x : cvqcPrivate5_Word (2 * (3 * 7 ^ v))) : Prop :=
  let p := if inX then (2 : Fin 3) else 1
  let q := if xor secondRotated inX then (2 : Fin 3) else 1
  let decode := if inX then strictDecX (checks v) else strictDecZ (checks v)
  trapBlock (pairBlock x 0) p = 0 ∧ trapBlock (pairBlock x 1) q = 0 ∧
    ∃ b, decode (cvqcPrivate5_pairData x).1 = some b ∧ decode (cvqcPrivate5_pairData x).2 = some b

theorem trapPairAcceptZ_iff (v : ℕ) (secondRotated : Bool) (x : cvqcPrivate5_Word (2 * (3 * 7 ^ v))) :
    trapPairAccept v secondRotated false x ↔ x ∈ trapPairSpace v secondRotated := by
  rw [cvqcPrivate5_mem_trapPairSpace, trapPairAccept]
  simp only [Bool.false_eq_true, Bool.xor_false, if_false, cvqcPrivate5_strictDecPair_iff]
  tauto

theorem trapPairAcceptX_iff (v : ℕ) (secondRotated : Bool) (x : cvqcPrivate5_Word (2 * (3 * 7 ^ v))) :
    trapPairAccept v secondRotated true x ↔ x ∈ cssPhaseStabilizers (trapPairSpace v secondRotated) := by
  rw [trapPairPhaseStabilizers_iff]
  unfold trapPairAccept
  change (trapBlock (pairBlock x 0) 2 = 0 ∧
    trapBlock (pairBlock x 1) (if xor secondRotated true then 2 else 1) = 0 ∧
      (∃ b, strictDecZ (checks v) (cvqcPrivate5_pairData x).1 = some b ∧ strictDecZ (checks v) (cvqcPrivate5_pairData x).2 = some b)) ↔ _
  rw [cvqcPrivate5_strictDecPair_iff]
  cases secondRotated <;> simp <;> tauto

noncomputable def framedTrapLogical (v : ℕ) (zeroSlot : Fin 3) (b : Bool)
    (x : cvqcPrivate5_Word (3 * 7 ^ v)) : ℂ :=
  (logicalState v b).ofLp (bitsOfZMod (trapBlock x 0)) *
    (if trapBlock x zeroSlot = 0 then 1 else 0) * plusTrapAmplitude (7 ^ v)

/-- Trap-encoded EPR amplitudes in the common CSS frame. The rotated second block uses
the exchanged trap slots. -/
noncomputable def trapPairAmplitudes (v : ℕ) (secondRotated : Bool) (x : cvqcPrivate5_Word (2 * (3 * 7 ^ v))) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    ∑ b : Bool, framedTrapLogical v 1 b (pairBlock x 0) *
      framedTrapLogical v (if secondRotated then 2 else 1) b (pairBlock x 1)

noncomputable def trapPairScale (v : ℕ) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (logicalNormalization v * plusTrapAmplitude (7 ^ v)) ^ 2

theorem trapPairAmplitudes_css (v : ℕ) (secondRotated : Bool) :
    trapPairAmplitudes v secondRotated =
      cssAmplitudes (trapPairSpace v secondRotated) (trapPairScale v) := by
  classical
  funext x
  let l := trapBlock (pairBlock x 0) 0
  let r := trapBlock (pairBlock x 1) 0
  let a := trapBlock (pairBlock x 0) 1
  let b := trapBlock (pairBlock x 1) (if secondRotated then 2 else 1)
  have hMem : x ∈ trapPairSpace v secondRotated ↔
      l ∈ binDual (checks v) ∧ r ∈ binDual (checks v) ∧ logicalParity l = logicalParity r ∧ a = 0 ∧ b = 0 := by
    rw [cvqcPrivate5_mem_trapPairSpace]
    change ((l ∈ binDual (checks v) ∧ r ∈ binDual (checks v) ∧ cvqcPrivate5_parityValue l = cvqcPrivate5_parityValue r) ∧
      a = 0 ∧ b = 0) ↔ _
    rw [← cvqcPrivate5_logicalParity_match]
    tauto
  unfold cssAmplitudes
  rw [if_congr hMem rfl rfl]
  unfold trapPairAmplitudes framedTrapLogical
  simp only [logicalState_amplitude, Fintype.sum_bool]
  dsimp only [l, r, a, b]
  by_cases hl : l ∈ binDual (checks v) <;> by_cases hr : r ∈ binDual (checks v) <;>
    by_cases ha : a = 0 <;> by_cases hb : b = 0
  all_goals dsimp only [l, r, a, b] at hl hr ha hb
  all_goals simp [hl, hr, ha, hb]
  cases h₁ : logicalParity (trapBlock (pairBlock x 0) 0) <;>
    cases h₂ : logicalParity (trapBlock (pairBlock x 1) 0) <;> simp_all [trapPairScale] <;> ring

/-- The physical CNOTs preserve the framed trap-encoded EPR tensor. -/
theorem trapPair_ideal_transversal (v : ℕ) (secondRotated : Bool) (x : Fin 4 → cvqcPrivate5_Word (2 * (3 * 7 ^ v))) :
    (∏ j : Fin 4, trapPairAmplitudes v secondRotated (transversalBackward x j)) =
      ∏ j : Fin 4, trapPairAmplitudes v secondRotated (x j) := by
  simp only [trapPairAmplitudes_css]
  exact fourCSS_ideal_transversalBackward _ _ x

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationTrapHadamard


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms Steane CSS

private abbrev cvqcPrivate6_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate6_HalfWidth (v : ℕ) := 3 * 7 ^ v

/-- The coordinatewise pullback of the reversed-control circuit on the second halves. -/
def transversalBackwardReverse {n : ℕ} (x : Fin 4 → cvqcPrivate6_Word n) : Fin 4 → cvqcPrivate6_Word n :=
  ![x 0 + x 1, x 1, (x 2 + x 0) + x 3, x 3]

theorem transversalBackwardReverse_coordinate {n : ℕ} (x : Fin 4 → cvqcPrivate6_Word n) (copy : Fin 4) (j : Fin n) :
    decide (transversalBackwardReverse x copy j = 1) =
      backwardReverseControls (fun k => decide (x k j = 1)) copy := by
  have h : ∀ a b : ZMod 2, decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide
  fin_cases copy <;> simp [transversalBackwardReverse, backwardReverseControls, h]

/-- The exact aligned physical CNOT pattern for the Hadamard-pair circuit. -/
def trapHadamardBackward {n : ℕ} (x : Fin 4 → cvqcPrivate6_Word (2 * n)) (j : Fin 4) : cvqcPrivate6_Word (2 * n) :=
  pairJoin ![transversalBackward (fun k => pairBlock (x k) 0) j,
    transversalBackwardReverse (fun k => pairBlock (x k) 1) j]

private def cvqcPrivate6_halfLegal (v : ℕ) : AddSubgroup (cvqcPrivate6_Word (cvqcPrivate6_HalfWidth v)) where
  carrier := {x | trapBlock x 0 ∈ binDual (checks v) ∧ trapBlock x 1 = 0}
  zero_mem' := ⟨(binDual (checks v)).zero_mem, rfl⟩
  add_mem' := by
    intro x y hx hy
    change trapBlock x 0 ∈ binDual (checks v) ∧ trapBlock x 1 = 0 at hx
    change trapBlock y 0 ∈ binDual (checks v) ∧ trapBlock y 1 = 0 at hy
    change trapBlock x 0 + trapBlock y 0 ∈ binDual (checks v) ∧ trapBlock x 1 + trapBlock y 1 = 0
    exact ⟨(binDual (checks v)).add_mem hx.1 hy.1, by rw [hx.2, hy.2, zero_add]⟩
  neg_mem' := by
    intro x hx
    change trapBlock x 0 ∈ binDual (checks v) ∧ trapBlock x 1 = 0 at hx
    change -trapBlock x 0 ∈ binDual (checks v) ∧ -trapBlock x 1 = 0
    exact ⟨(binDual (checks v)).neg_mem hx.1, by rw [hx.2, neg_zero]⟩

private theorem cvqcPrivate6_transversalBackwardReverse_iff {n : ℕ} (V : AddSubgroup (cvqcPrivate6_Word n))
    (x : Fin 4 → cvqcPrivate6_Word n) : (∀ j, transversalBackwardReverse x j ∈ V) ↔ ∀ j, x j ∈ V := by
  constructor
  · intro h
    have h₁ : x 1 ∈ V := h 1
    have h₃ : x 3 ∈ V := h 3
    have h₀ : x 0 ∈ V := (V.add_mem_cancel_right h₁).mp (h 0)
    have h₂ : x 2 ∈ V := (V.add_mem_cancel_right h₀).mp ((V.add_mem_cancel_right h₃).mp (h 2))
    intro j
    fin_cases j <;> assumption
  · intro h j
    fin_cases j <;> simp [transversalBackwardReverse, h, V.add_mem]

private theorem cvqcPrivate6_transversalBackward_iff {n : ℕ} (V : AddSubgroup (cvqcPrivate6_Word n))
    (x : Fin 4 → cvqcPrivate6_Word n) : (∀ j, transversalBackward x j ∈ V) ↔ ∀ j, x j ∈ V := by
  constructor
  · intro h
    have h₂ : x 2 ∈ V := h 2
    have h₃ : x 3 ∈ V := (V.add_mem_cancel_right h₂).mp (h 3)
    have h₀ : x 0 ∈ V := (V.add_mem_cancel_right h₂).mp (h 0)
    have h₁ : x 1 ∈ V := (V.add_mem_cancel_right (V.add_mem h₀ h₂)).mp (h 1)
    intro j
    fin_cases j <;> assumption
  · intro h j
    fin_cases j <;> simp [transversalBackward, h, V.add_mem]

private def cvqcPrivate6_dataParity {n : ℕ} (x : cvqcPrivate6_Word (3 * n)) : ZMod 2 := ∑ j, trapBlock x 0 j

@[simp] private theorem cvqcPrivate6_dataParity_add {n : ℕ} (x y : cvqcPrivate6_Word (3 * n)) :
    cvqcPrivate6_dataParity (x + y) = cvqcPrivate6_dataParity x + cvqcPrivate6_dataParity y := by
  simp [cvqcPrivate6_dataParity, trapBlock, Finset.sum_add_distrib]

private theorem cvqcPrivate6_mixed_parity_preserved {n : ℕ} (a b : Fin 4 → cvqcPrivate6_Word (3 * n)) :
    (∑ j : Fin 4, cvqcPrivate6_dataParity (transversalBackward a j) * cvqcPrivate6_dataParity (transversalBackwardReverse b j)) =
      ∑ j : Fin 4, cvqcPrivate6_dataParity (a j) * cvqcPrivate6_dataParity (b j) := by
  simp [Fin.sum_univ_four, transversalBackward, transversalBackwardReverse]
  ring_nf
  simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

/-- Computational-basis amplitudes of the trap-encoded Hadamard pair before the frame
rotation. The two encoded logical labels have the paper's Hadamard sign. -/
noncomputable def trapHadamardAmplitudes (v : ℕ) (x : cvqcPrivate6_Word (2 * cvqcPrivate6_HalfWidth v)) : ℂ :=
  open Classical in
  if pairBlock x 0 ∈ cvqcPrivate6_halfLegal v ∧ pairBlock x 1 ∈ cvqcPrivate6_halfLegal v then
    ((1 / 2 : ℂ) * (logicalNormalization v * plusTrapAmplitude (7 ^ v)) ^ 2) *
      PauliBinary.sign (cvqcPrivate6_dataParity (pairBlock x 0) * cvqcPrivate6_dataParity (pairBlock x 1))
  else 0

private theorem cvqcPrivate6_phase_eq_parity_bit {n : ℕ} (x : cvqcPrivate6_Word (3 * n)) :
    cvqcPrivate6_dataParity x = if logicalParity (trapBlock x 0) then 1 else 0 := by
  change cvqcPrivate6_dataParity x = if decide (cvqcPrivate6_dataParity x = 1) then 1 else 0
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (cvqcPrivate6_dataParity x) with h | h <;> simp [h]

/-- These amplitudes equal the linear trap encoding of the Hadamard pair, including both
logical basis labels and both sets of traps. -/
theorem trapHadamardAmplitudes_eq_encoded (v : ℕ) (x : cvqcPrivate6_Word (2 * cvqcPrivate6_HalfWidth v)) :
    trapHadamardAmplitudes v x =
      ∑ a : Bool, ∑ b : Bool, hadamardPair a b * framedTrapLogical v 1 a (pairBlock x 0) *
        framedTrapLogical v 1 b (pairBlock x 1) := by
  classical
  let l := trapBlock (pairBlock x 0) 0
  let r := trapBlock (pairBlock x 1) 0
  let a := trapBlock (pairBlock x 0) 1
  let b := trapBlock (pairBlock x 1) 1
  have hMem : (pairBlock x 0 ∈ cvqcPrivate6_halfLegal v ∧ pairBlock x 1 ∈ cvqcPrivate6_halfLegal v) ↔
      (l ∈ binDual (checks v) ∧ a = 0) ∧ (r ∈ binDual (checks v) ∧ b = 0) := Iff.rfl
  unfold trapHadamardAmplitudes
  rw [if_congr hMem rfl rfl]
  simp only [framedTrapLogical, logicalState_amplitude, Fintype.sum_bool, cvqcPrivate6_phase_eq_parity_bit]
  dsimp only [l, r, a, b]
  by_cases hl : l ∈ binDual (checks v) <;> by_cases hr : r ∈ binDual (checks v) <;>
    by_cases ha : a = 0 <;> by_cases hb : b = 0
  all_goals dsimp only [l, r, a, b] at hl hr ha hb
  all_goals simp [hl, hr, ha, hb]
  cases h₁ : logicalParity (trapBlock (pairBlock x 0) 0) <;>
    cases h₂ : logicalParity (trapBlock (pairBlock x 1) 0) <;> simp_all [hadamardPair] <;> ring

private theorem cvqcPrivate6_trapHadamard_four_formula (v : ℕ) (x : Fin 4 → cvqcPrivate6_Word (2 * cvqcPrivate6_HalfWidth v)) :
    (∏ j : Fin 4, trapHadamardAmplitudes v (x j)) =
      open Classical in
      if ∀ j : Fin 4, pairBlock (x j) 0 ∈ cvqcPrivate6_halfLegal v ∧ pairBlock (x j) 1 ∈ cvqcPrivate6_halfLegal v then
        ((1 / 2 : ℂ) * (logicalNormalization v * plusTrapAmplitude (7 ^ v)) ^ 2) ^ 4 *
          PauliBinary.sign (∑ j : Fin 4, cvqcPrivate6_dataParity (pairBlock (x j) 0) * cvqcPrivate6_dataParity (pairBlock (x j) 1))
      else 0 := by
  classical
  by_cases h : ∀ j : Fin 4, pairBlock (x j) 0 ∈ cvqcPrivate6_halfLegal v ∧ pairBlock (x j) 1 ∈ cvqcPrivate6_halfLegal v
  · rw [if_pos h]
    simp only [trapHadamardAmplitudes, if_pos (h _), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    simp only [Fin.prod_univ_four, Fin.sum_univ_four, PauliBinary.sign_add, mul_pow, mul_assoc]
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold trapHadamardAmplitudes
    exact if_neg (fun hj' => hj hj'.1 hj'.2)

/-- Physical ideal correctness of the trap-encoded Hadamard-pair CNOT pattern. -/
theorem trapHadamard_ideal_transversal (v : ℕ) (x : Fin 4 → cvqcPrivate6_Word (2 * cvqcPrivate6_HalfWidth v)) :
    (∏ j : Fin 4, trapHadamardAmplitudes v (trapHadamardBackward x j)) =
      ∏ j : Fin 4, trapHadamardAmplitudes v (x j) := by
  classical
  let a : Fin 4 → cvqcPrivate6_Word (cvqcPrivate6_HalfWidth v) := fun j => pairBlock (x j) 0
  let b : Fin 4 → cvqcPrivate6_Word (cvqcPrivate6_HalfWidth v) := fun j => pairBlock (x j) 1
  have hl (j : Fin 4) : pairBlock (trapHadamardBackward x j) 0 = transversalBackward a j := by
    simp [trapHadamardBackward, a]
  have hr (j : Fin 4) : pairBlock (trapHadamardBackward x j) 1 = transversalBackwardReverse b j := by
    simp [trapHadamardBackward, b]
  have hLegal : (∀ j : Fin 4, transversalBackward a j ∈ cvqcPrivate6_halfLegal v ∧
      transversalBackwardReverse b j ∈ cvqcPrivate6_halfLegal v) ↔ ∀ j : Fin 4, a j ∈ cvqcPrivate6_halfLegal v ∧ b j ∈ cvqcPrivate6_halfLegal v := by
    rw [forall_and, forall_and, cvqcPrivate6_transversalBackward_iff, cvqcPrivate6_transversalBackwardReverse_iff]
  rw [cvqcPrivate6_trapHadamard_four_formula, cvqcPrivate6_trapHadamard_four_formula]
  simp only [hl, hr]
  by_cases hh : ∀ j : Fin 4, a j ∈ cvqcPrivate6_halfLegal v ∧ b j ∈ cvqcPrivate6_halfLegal v
  · rw [if_pos (hLegal.mpr hh), if_pos hh, cvqcPrivate6_mixed_parity_preserved]
  · rw [if_neg (fun h => hh (hLegal.mp h)), if_neg hh]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ExtendedPauliDilation


set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open scoped Matrix

theorem central_mul_coords {n : ℕ} (g : ExtendedPauli n) (p : ZMod 4) :
    g * central n p = ⟨g.phase + p, g.word⟩ := by
  apply ExtendedPauli.ext
  · simp [central, ExtendedPauliLetter.phaseTwist_identity]
  · funext i
    simp [central, ExtendedPauliLetter.product_identity]

theorem central_two_squared (n : ℕ) : central n 2 * central n 2 = 1 := by
  rw [central_mul]
  rfl

private theorem cvqcPrivate7_I_pow_add_two (p : ZMod 4) :
    Complex.I ^ (p + 2).val = -(Complex.I ^ p.val) := by
  have h₄ : Complex.I ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [ZMod.val_add]
  change Complex.I ^ ((p.val + 2) % 4) = _
  rw [← pow_eq_pow_mod (p.val + 2) h₄, pow_add, Complex.I_sq, mul_neg_one]

/-- Extend candidate words by their fixed scalar phases. No multiplication
assumption on the unphased candidate words is needed. -/
noncomputable def phaseExtend {n : ℕ} {A : Type*} (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ)
    (g : ExtendedPauli n) : Matrix A A ℂ :=
  (Complex.I ^ g.phase.val) • f g.word

theorem phaseExtend_sign {n : ℕ} {A : Type*} (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ)
    (g : ExtendedPauli n) : phaseExtend f (g * central n 2) = -phaseExtend f g := by
  rw [central_mul_coords]
  simp only [phaseExtend, cvqcPrivate7_I_pow_add_two, neg_smul]

private theorem cvqcPrivate7_phaseExtend_isometry {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ) (hf : ∀ w, (f w)ᴴ * f w = 1)
    (g : ExtendedPauli n) : (phaseExtend f g)ᴴ * phaseExtend f g = 1 := by
  let c := Complex.I ^ g.phase.val
  have hNorm : ‖c‖ = 1 := by simp [c]
  have hOne : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm]
    norm_num
  change (c • f g.word)ᴴ * (c • f g.word) = 1
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hOne, hf, one_smul]

/-- The checked stability isometry has its image entirely in the sector with
the physical Pauli sign. The same isometry works for every input state. -/
theorem phaseExtendedDilation {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (f : (Fin n → ExtendedPauliLetter) → Matrix A A ℂ) (hf : ∀ w, (f w)ᴴ * f w = 1) :
    let V := groupDilation (phaseExtend f)
    let P := groupDilationMinusSector (central n 2)
    Vᴴ * V = 1 ∧ P * V = V ∧ Pᴴ = P ∧ P * P = P := by
  refine ⟨groupDilation_isometry _ (cvqcPrivate7_phaseExtend_isometry f hf),
    groupDilationMinusSector_fixes _ _ (phaseExtend_sign f), ?_, ?_⟩
  · exact groupDilationMinusSector_adjoint _ (central_two_squared n)
  · exact groupDilationMinusSector_square _ (central_two_squared n)

end QSampVerif.ExtendedPauli

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TrapCodeHomomorphism


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

abbrev BinaryWord (ι : Type*) := ι → ZMod 2

/-- The two binary masks of the pad `X^x Z^z` on a ciphertext register. -/
structure Pad (ι : Type*) where
  x : BinaryWord ι
  z : BinaryWord ι

private theorem cvqcPrivate8_word_add_self {ι : Type*} (x : BinaryWord ι) : x + x = 0 := by
  have h : ∀ b : ZMod 2, b + b = 0 := by decide
  exact funext fun i => h (x i)

/-- Decode the computational-basis label by removing its X mask and undoing the wire permutation. -/
def rawZIndex {ι : Type*} (π : Equiv.Perm ι) (p : Pad ι) (a : BinaryWord ι) : BinaryWord ι :=
  (a + p.x) ∘ π

/-- Apply the permuted Pauli encryption to an amplitude vector with a reference register. -/
noncomputable def encrypt {ι Ref : Type*} [Fintype ι] (π : Equiv.Perm ι) (p : Pad ι)
    (ψ : BinaryWord ι → Ref → ℂ) (a : BinaryWord ι) (r : Ref) : ℂ :=
  sign (p.z ⬝ᵥ (a + p.x)) * ψ (rawZIndex π p a) r

/-- Independently pad two jointly distributed quantum registers, using the same permutation. -/
noncomputable def encryptPair {ι Ref : Type*} [Fintype ι] (π : Equiv.Perm ι) (p q : Pad ι)
    (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : BinaryWord ι) (r : Ref) : ℂ :=
  sign (p.z ⬝ᵥ (a + p.x) + q.z ⬝ᵥ (b + q.x)) * ψ (rawZIndex π p a) (rawZIndex π q b) r

/-- Coordinatewise CNOT, viewed as an operation on joint amplitudes. -/
def cnot {ι Ref : Type*} (φ : BinaryWord ι → BinaryWord ι → Ref → ℂ)
    (a b : BinaryWord ι) (r : Ref) : ℂ :=
  φ a (b + a) r

/-- The key update `(x₁,x₂+x₁,z₁+z₂,z₂)` from Section 9. -/
def cnotPadUpdate {ι : Type*} (p q : Pad ι) : Pad ι × Pad ι :=
  (⟨p.x, p.z + q.z⟩, ⟨q.x + p.x, q.z⟩)

/-- The homomorphic CNOT key update is exact on arbitrary entangled two-block amplitudes. -/
theorem cnot_encryptPair {ι Ref : Type*} [Fintype ι] (π : Equiv.Perm ι) (p q : Pad ι)
    (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : BinaryWord ι) (r : Ref) :
    cnot (encryptPair π p q ψ) a b r =
      encryptPair π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2 (cnot ψ) a b r := by
  have hWord : (b + (q.x + p.x)) + (a + p.x) = (b + a) + q.x := by
    calc
      _ = ((b + a) + q.x) + (p.x + p.x) := by abel
      _ = _ := by rw [cvqcPrivate8_word_add_self, add_zero]
  have hMask : (p.z + q.z) ⬝ᵥ (a + p.x) + q.z ⬝ᵥ (b + (q.x + p.x)) =
      p.z ⬝ᵥ (a + p.x) + q.z ⬝ᵥ ((b + a) + q.x) := by
    rw [← hWord, add_dotProduct, dotProduct_add q.z (b + (q.x + p.x)) (a + p.x)]
    abel
  simp only [cnot, encryptPair, cnotPadUpdate, rawZIndex, hMask]
  suffices hIndex : ((b + (q.x + p.x)) ∘ π) + ((a + p.x) ∘ π) =
      (((b + a) + q.x) ∘ π) by rw [hIndex]
  change ((b + (q.x + p.x)) + (a + p.x)) ∘ π = _
  rw [hWord]

/-- One trap-code block has a data part, a zero-trap part, and a plus-trap part. -/
abbrev Block (ι : Type*) := BinaryWord (Fin 3 × ι)

def dataPart {ι : Type*} (a : Block ι) : BinaryWord ι := fun i => a (0, i)

def zeroTraps {ι : Type*} (a : Block ι) : Prop := ∀ i, a (1, i) = 0

/-- The computational-basis amplitude of the independent plus-trap part. -/
noncomputable def plusTrapScale (ι : Type*) [Fintype ι] : ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card ι

/-- Append the two ideal trap registers on each of two entangled encoded data blocks. -/
noncomputable def attachTrapsPair {ι Ref : Type*} [Fintype ι]
    (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : Block ι) (r : Ref) : ℂ :=
  open Classical in if zeroTraps a ∧ zeroTraps b
    then plusTrapScale ι ^ 2 * ψ (dataPart a) (dataPart b) r else 0

theorem cnot_attachTrapsPair {ι Ref : Type*} [Fintype ι]
    (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : Block ι) (r : Ref) :
    cnot (attachTrapsPair ψ) a b r = attachTrapsPair (cnot ψ) a b r := by
  classical
  unfold cnot attachTrapsPair
  by_cases ha : zeroTraps a
  · have hZero : zeroTraps (b + a) ↔ zeroTraps b := by
      have hAt (i : ι) : a (1, i) = 0 := ha i
      simp only [zeroTraps, Pi.add_apply, hAt, add_zero]
    rw [hZero]
    rfl
  · simp [ha]

/-- A transversal CNOT preserves the ideal trap registers and updates the two keys. -/
theorem homomorphicCNOT_traps {ι Ref : Type*} [Fintype ι] (π : Equiv.Perm (Fin 3 × ι))
    (p q : Pad (Fin 3 × ι)) (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ)
    (a b : Block ι) (r : Ref) :
    cnot (encryptPair π p q (attachTrapsPair ψ)) a b r =
      encryptPair π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2 (attachTrapsPair (cnot ψ)) a b r := by
  have hFun : cnot (attachTrapsPair ψ) = attachTrapsPair (cnot ψ) := by
    funext a b r
    exact cnot_attachTrapsPair ψ a b r
  rw [cnot_encryptPair, hFun]

/-- Unpad a raw computational-basis report, check the zero traps, then strictly decode. -/
noncomputable def decodeRawZ {ι : Type*} (decode : BinaryWord ι → Option Bool)
    (π : Equiv.Perm (Fin 3 × ι)) (p : Pad (Fin 3 × ι)) (raw : Block ι) : Option Bool :=
  open Classical in
  let a := rawZIndex π p raw
  if zeroTraps a then decode (dataPart a) else none

/-- The encoded one-qubit state with ideal traps, in computational-basis amplitudes. -/
noncomputable def encodeWithTraps {Ref : Type*} (v : ℕ) (ψ : Bool → Ref → ℂ)
    (a : Block (Fin (7 ^ v))) (r : Ref) : ℂ :=
  open Classical in if zeroTraps a then plusTrapScale (Fin (7 ^ v)) *
    ∑ b : Bool, (CSS.logicalState v b).ofLp (bitsOfZMod (dataPart a)) * ψ b r else 0

/-- For a raw Z-basis outcome, an honest encrypted block has zero amplitude on rejection.
On acceptance its reference amplitude is the ideal decoded branch times a raw-report scalar. -/
theorem decodeRawZ_branch {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v)))
    (p : Pad (Fin 3 × Fin (7 ^ v))) (ψ : Bool → Ref → ℂ)
    (raw : Block (Fin (7 ^ v))) (r : Ref) :
    encrypt π p (encodeWithTraps v ψ) raw r =
      match decodeRawZ (strictDecZ (Steane.checks v)) π p raw with
      | none => 0
      | some b => sign (p.z ⬝ᵥ (raw + p.x)) * plusTrapScale (Fin (7 ^ v)) *
          CSS.logicalNormalization v * ψ b r := by
  classical
  let a := rawZIndex π p raw
  let c := dataPart a
  have hCheck : c ∈ binDual (Steane.checks v) ↔ ∀ w ∈ Steane.checks v, w ⬝ᵥ c = 0 := Iff.rfl
  have hParity : decide ((fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ⬝ᵥ c = 1) = CSS.logicalParity c := by
    change decide ((fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ⬝ᵥ c = 1) =
      decide ((∑ i, c i) = 1)
    simp [dotProduct]
  unfold encrypt encodeWithTraps decodeRawZ
  dsimp only
  change sign (p.z ⬝ᵥ (raw + p.x)) *
      (if zeroTraps a then plusTrapScale (Fin (7 ^ v)) *
        ∑ b : Bool, (CSS.logicalState v b).ofLp (bitsOfZMod c) * ψ b r else 0) =
    match (if zeroTraps a then strictDecZ (Steane.checks v) c else none) with
    | none => 0
    | some b => sign (p.z ⬝ᵥ (raw + p.x)) * plusTrapScale (Fin (7 ^ v)) *
        CSS.logicalNormalization v * ψ b r
  by_cases ht : zeroTraps a
  · rw [if_pos ht, if_pos ht]
    by_cases hCode : c ∈ binDual (Steane.checks v)
    · rw [strictDecZ, if_pos (hCheck.mp hCode), hParity]
      simp only [CSS.logicalState_amplitude, hCode, true_and, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]
    · rw [strictDecZ, if_neg (hCheck.not.mp hCode)]
      simp only [CSS.logicalState_amplitude, hCode, false_and, if_false, zero_mul,
        Finset.sum_const_zero, mul_zero]
  · rw [if_neg ht, if_neg ht, mul_zero]


private theorem cvqcPrivate8_bitsOfZMod_add {n : ℕ} (u v : BinaryWord (Fin n)) :
    bitsOfZMod (u + v) = fun i => xor (bitsOfZMod u i) (bitsOfZMod v i) := by
  have h : ∀ a b : ZMod 2, decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
    decide
  exact funext fun i => h (u i) (v i)

private theorem cvqcPrivate8_act_transversalCNOT_binary {n : ℕ}
    (φ : EuclideanSpace ℂ (Qubits n × Qubits n)) (a b : BinaryWord (Fin n)) :
    (act (transversalCNOT n) φ).ofLp (bitsOfZMod a, bitsOfZMod b) =
      φ.ofLp (bitsOfZMod a, bitsOfZMod (b + a)) := by
  change (∑ p, transversalCNOT n (bitsOfZMod a, bitsOfZMod b) p * φ.ofLp p) = _
  have hEntry (p : Qubits n × Qubits n) :
      transversalCNOT n (bitsOfZMod a, bitsOfZMod b) p =
        if p = (bitsOfZMod a, bitsOfZMod (b + a)) then 1 else 0 := by
    obtain ⟨p, q⟩ := p
    obtain ⟨u, rfl⟩ := (bitsEquiv n).surjective p
    obtain ⟨v, rfl⟩ := (bitsEquiv n).surjective q
    simp only [bitsEquiv_apply, transversalCNOT, Matrix.of_apply, ← cvqcPrivate8_bitsOfZMod_add]
    apply if_congr _ rfl rfl
    simp only [← bitsEquiv_apply, Prod.mk.injEq, Equiv.apply_eq_iff_eq]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      rw [h, add_assoc, cvqcPrivate8_word_add_self, add_zero]
    · rintro ⟨rfl, rfl⟩
      simp only [true_and, add_assoc, cvqcPrivate8_word_add_self, add_zero]
  simp only [hEntry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Encode an arbitrary two-qubit vector in the two independently encoded Steane blocks. -/
noncomputable def encodeSteanePair (v : ℕ) (ψ : Bool × Bool → ℂ) :
    EuclideanSpace ℂ (Qubits (7 ^ v) × Qubits (7 ^ v)) :=
  ∑ p : Bool × Bool, ψ p • tensorVec (CSS.logicalState v p.1) (CSS.logicalState v p.2)

private def cvqcPrivate8_logicalCnot : Bool × Bool ≃ Bool × Bool where
  toFun p := (p.1, xor p.1 p.2)
  invFun p := (p.1, xor p.1 p.2)
  left_inv p := by rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl
  right_inv p := by rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl

/-- The verified Steane basis identity for CNOT extends to general two-qubit vectors. -/
theorem transversalCNOT_encodeSteanePair (v : ℕ) (ψ : Bool × Bool → ℂ) :
    act (transversalCNOT (7 ^ v)) (encodeSteanePair v ψ) =
      encodeSteanePair v (fun p => ψ (p.1, xor p.1 p.2)) := by
  let T := Matrix.toEuclideanCLM (n := Qubits (7 ^ v) × Qubits (7 ^ v)) (𝕜 := ℂ) (transversalCNOT (7 ^ v))
  change T (∑ p : Bool × Bool, ψ p • tensorVec (CSS.logicalState v p.1) (CSS.logicalState v p.2)) = _
  rw [map_sum]
  simp only [map_smul]
  have hLocal (p : Bool × Bool) : T (tensorVec (CSS.logicalState v p.1) (CSS.logicalState v p.2)) =
      tensorVec (CSS.logicalState v p.1) (CSS.logicalState v (xor p.1 p.2)) :=
    CSS.logicalState_CNOT v p.1 p.2
  simp only [hLocal, encodeSteanePair]
  refine Fintype.sum_equiv cvqcPrivate8_logicalCnot _ _ ?_
  rintro ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- The joint encoded data amplitudes, leaving an arbitrary reference register alone. -/
noncomputable def steanePairAmplitude {Ref : Type*} (v : ℕ) (ψ : Bool × Bool → Ref → ℂ)
    (a b : BinaryWord (Fin (7 ^ v))) (r : Ref) : ℂ :=
  (encodeSteanePair v (fun p => ψ p r)).ofLp (bitsOfZMod a, bitsOfZMod b)

theorem cnot_steanePairAmplitude {Ref : Type*} (v : ℕ) (ψ : Bool × Bool → Ref → ℂ) :
    cnot (steanePairAmplitude v ψ) =
      steanePairAmplitude v (fun p r => ψ (p.1, xor p.1 p.2) r) := by
  funext a b r
  have h := congrArg (fun s : EuclideanSpace ℂ (Qubits (7 ^ v) × Qubits (7 ^ v)) =>
    s.ofLp (bitsOfZMod a, bitsOfZMod b)) (transversalCNOT_encodeSteanePair v (fun p => ψ p r))
  simpa only [cvqcPrivate8_act_transversalCNOT_binary, steanePairAmplitude, cnot] using h

/-- Section 9's CNOT implements the ideal logical gate under the two updated trap-code keys,
including when the logical inputs are entangled with a reference. -/
theorem homomorphicCNOT_encoded {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p q : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool × Bool → Ref → ℂ) (a b : Block (Fin (7 ^ v))) (r : Ref) :
    cnot (encryptPair π p q (attachTrapsPair (steanePairAmplitude v ψ))) a b r =
      encryptPair π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2
        (attachTrapsPair (steanePairAmplitude v (fun s t => ψ (s.1, xor s.1 s.2) t))) a b r := by
  rw [homomorphicCNOT_traps, cnot_steanePairAmplitude]

end QSampVerif.TrapCode

end


