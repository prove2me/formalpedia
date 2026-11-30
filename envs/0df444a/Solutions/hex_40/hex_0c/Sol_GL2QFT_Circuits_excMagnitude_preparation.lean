-- Prove2me | solution 1 for GL2QFT.Circuits.excMagnitude_preparation
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T03:32:15.008871+00:00
-- url     : https://prove2.me/submissions/cbb2e536-0011-45e3-b381-9b48f7e00cac

import Theorems.hex_7e.hex_ba.Thm_GL2QFT_Circuits_excMagnitude_proposal
import Theorems.hex_7c.hex_b1.Thm_GL2QFT_Circuits_excNormal_closedForm
import Theorems.hex_79.hex_ee.Thm_GL2QFT_Circuits_excColumns_gram
import Theorems.hex_d7.hex_aa.Thm_GL2QFT_Circuits_zeroWordPhase_uniform
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_40.hex_8f.Thm_GL2QFT_Circuits_uniformlyImplementsOn_adjoint
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

/-! Exact amplitude amplification of the unsigned exceptional packet.
The character and normalization facts adapt dmitry’s proof of theorem_6_27.
The gate semantics, label injectivity, field parser, and uniform printer
adapt the previous proofs of zeroWordPhase_uniform and excSlot_uniform and
the earlier GL2QFT circuit work acknowledged there (Apache-2.0). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace SortToolbox.Engine

lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket, PiLp.single_apply]

lemma norm_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) : ‖ket x‖ = 1 := by
  simp [ket]

lemma act_one {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) ψ = ψ := by
  apply WithLp.ofLp_injective
  funext y
  simp [act]

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective
  funext y
  simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A (u + v) = act A u + act A v := by
  apply WithLp.ofLp_injective
  funext y
  simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (u : EuclideanSpace ℂ ι) :
    act A (c • u) = c • act A u := by
  apply WithLp.ofLp_injective
  funext y
  simp [act, Matrix.mulVec_smul]

lemma act_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (A : Matrix ι ι ℂ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ k ∈ s, f k) = ∑ k ∈ s, act A (f k) := by
  induction s using Finset.induction_on with
  | empty =>
      apply WithLp.ofLp_injective
      funext y
      simp [act]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, act_add, ih, Finset.sum_insert ha]

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (x : ι) :
    act A (ket x) = ∑ y : ι, A y x • ket y := by
  apply WithLp.ofLp_injective
  funext z
  simp [act, Matrix.mulVec, dotProduct, ket_apply]

lemma matrix_eq_of_act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (h : ∀ x : ι, act A (ket x) = act B (ket x)) : A = B := by
  ext y x
  have hx := congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp y) (h x)
  simpa [act, Matrix.mulVec, dotProduct, ket_apply] using hx

lemma act_permMat {X : Type} [Fintype X] [DecidableEq X] (f : X → X) (x : X) :
    act (permMat f) (ket x) = ket (f x) := by
  rw [act_ket, Finset.sum_eq_single (f x)]
  · simp [permMat]
  · intro y _ hy
    simp [permMat, hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma circUnitary_nil {n : ℕ} : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_cons {n : ℕ} (g : Instr n) (c : List (Instr n)) :
    circUnitary (g :: c) = circUnitary c * embedOp (instrApp g).gate.mat (instrApp g).wires := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  induction c₁ with
  | nil => simp [circUnitary_nil]
  | cons g gs ih =>
      rw [List.cons_append, circUnitary_cons, ih, circUnitary_cons, mul_assoc]

lemma embedOp_one {k n : ℕ} (w : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) w = 1 := by
  ext y z
  by_cases hyz : y = z
  · subst hyz
    simp only [embedOp, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, implies_true]
  · by_cases ha : ∀ a ∉ Set.range w, y a = z a
    · have hweq : y ∘ w ≠ z ∘ w := by
        intro h
        apply hyz
        funext a
        by_cases hmem : a ∈ Set.range w
        · rcases hmem with ⟨i, rfl⟩
          exact congrFun h i
        · exact ha a hmem
      simp only [embedOp, Matrix.of_apply, Matrix.one_apply, hyz, ↓reduceIte, if_pos ha, if_neg hweq]
    · simp only [embedOp, Matrix.of_apply, Matrix.one_apply, hyz, ↓reduceIte, if_neg ha]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  by_cases hout : ∀ a ∉ Set.range w, y a = z a
  · simp only [embedOp, Matrix.of_apply, if_pos hout, Matrix.mul_apply]
    let lift : Qubits k → Qubits n := fun u a =>
      if h : ∃ i, w i = a then u (Classical.choose h) else y a
    have hlift_w : ∀ u : Qubits k, lift u ∘ w = u := by
      intro u
      funext i
      have h : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [Function.comp_apply, lift, dif_pos h]
      rw [w.injective (Classical.choose_spec h)]
    have hlift_out : ∀ u : Qubits k, ∀ a ∉ Set.range w, lift u a = y a := by
      intro u a ha
      have hnot : ¬ ∃ i, w i = a := fun ⟨i, hi⟩ => ha ⟨i, hi⟩
      simp only [lift, dif_neg hnot]
    have hsum_filt :
        ∑ q : Qubits n,
            (if ∀ a ∉ Set.range w, y a = q a then A (y ∘ w) (q ∘ w) else 0) *
            (if ∀ a ∉ Set.range w, q a = z a then B (q ∘ w) (z ∘ w) else 0) =
          ∑ q ∈ Finset.univ.filter (fun q : Qubits n => ∀ a ∉ Set.range w, q a = y a),
            A (y ∘ w) (q ∘ w) * B (q ∘ w) (z ∘ w) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : ∀ a ∉ Set.range w, q a = y a
      · have hyq : ∀ a ∉ Set.range w, y a = q a := fun a ha => (hq a ha).symm
        have hqz : ∀ a ∉ Set.range w, q a = z a := fun a ha => (hq a ha).trans (hout a ha)
        simp only [if_pos hq, if_pos hyq, if_pos hqz]
      · have hyq : ¬ (∀ a ∉ Set.range w, y a = q a) := fun h => hq fun a ha => (h a ha).symm
        simp only [if_neg hq, if_neg hyq, zero_mul]
    rw [hsum_filt]
    change ∑ u : Qubits k, A (y ∘ w) u * B u (z ∘ w) = _
    refine Finset.sum_bij (fun u _ => lift u)
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_out u⟩)
      (fun u₁ _ u₂ _ h => by
        have := congrArg (fun x => x ∘ w) h
        simpa [hlift_w] using this)
      (fun q hq => by
        refine ⟨q ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        have hmem : ∀ a ∉ Set.range w, q a = y a := (Finset.mem_filter.mp hq).2
        by_cases ha : ∃ i, w i = a
        · rcases ha with ⟨i, hi⟩
          have hchoose : Classical.choose (⟨i, hi⟩ : ∃ j, w j = a) = i := by
            apply w.injective
            rw [Classical.choose_spec (⟨i, hi⟩ : ∃ j, w j = a), hi]
          simp only [lift, dif_pos (⟨i, hi⟩ : ∃ j, w j = a), hchoose, Function.comp_apply, hi]
        · have hnot : a ∉ Set.range w := fun ⟨i, hi⟩ => ha ⟨i, hi⟩
          simp only [lift, dif_neg ha, hmem a hnot])
      (fun u _ => by simp only [hlift_w])
  · simp only [embedOp, Matrix.of_apply, if_neg hout, Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : ∀ a ∉ Set.range w, y a = q a
    · have h2 : ¬ (∀ a ∉ Set.range w, q a = z a) :=
        fun h => hout fun a ha => (h1 a ha).trans (h a ha)
      simp only [if_pos h1, if_neg h2, mul_zero]
    · simp only [if_neg h1, zero_mul]

def mat1 (M : Matrix Bool Bool ℂ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  M.submatrix (fun b => b 0) (fun b => b 0)

def mat2 (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) : Matrix (Qubits 2) (Qubits 2) ℂ :=
  M.submatrix (fun b => (b 0, b 1)) (fun b => (b 0, b 1))

lemma mat1_conjTranspose (M : Matrix Bool Bool ℂ) :
    (mat1 M).conjTranspose = mat1 M.conjTranspose := rfl

lemma mat1_mul (A B : Matrix Bool Bool ℂ) :
    mat1 (A * B) = mat1 A * mat1 B := by
  let q1E : Qubits 1 ≃ Bool :=
    { toFun := fun q => q 0
      invFun := fun b _ => b
      left_inv := fun q => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  ext y z
  simp only [mat1, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv q1E.symm _ _ fun _ => rfl

lemma mat1_one : mat1 (1 : Matrix Bool Bool ℂ) = 1 := by
  ext y z
  have hiff : y 0 = z 0 ↔ y = z := by
    constructor
    · intro h; funext i; fin_cases i; exact h
    · intro h; subst h; rfl
  simp [mat1, Matrix.one_apply, hiff]

lemma mat2_conjTranspose (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (mat2 M).conjTranspose = mat2 M.conjTranspose := rfl

lemma mat2_mul (A B : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    mat2 (A * B) = mat2 A * mat2 B := by
  let q2E : Qubits 2 ≃ Bool × Bool :=
    { toFun := fun q => (q 0, q 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun q => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  ext y z
  simp only [mat2, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv q2E.symm _ _ fun _ => rfl

lemma mat2_one : mat2 (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) = 1 := by
  ext y z
  have hiff : (y 0, y 1) = (z 0, z 1) ↔ y = z := by
    constructor
    · intro h
      have h0 : y 0 = z 0 := congrArg Prod.fst h
      have h1 : y 1 = z 1 := congrArg Prod.snd h
      funext i; fin_cases i <;> assumption
    · intro h; subst h; rfl
  simp [mat2, Matrix.one_apply, hiff]

lemma embedOp_embedOp {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  by_cases h1 : ∀ a ∉ Set.range (w.trans e), y a = z a
  · have he : ∀ a ∉ Set.range e, y a = z a := by
      intro a ha
      exact h1 a fun ⟨i, hi⟩ => ha ⟨w i, hi⟩
    have hw : ∀ b ∉ Set.range w, (y ∘ e) b = (z ∘ e) b := by
      intro b hb
      exact h1 (e b) fun ⟨i, hi⟩ => hb ⟨i, e.injective hi⟩
    simp only [embedOp, Matrix.of_apply, if_pos h1, if_pos he, if_pos hw]
    rfl
  · by_cases he : ∀ a ∉ Set.range e, y a = z a
    · have hw : ¬ (∀ b ∉ Set.range w, (y ∘ e) b = (z ∘ e) b) := by
        intro hw
        apply h1
        intro a ha
        by_cases hae : a ∈ Set.range e
        · rcases hae with ⟨b, rfl⟩
          exact hw b fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩
        · exact he a hae
      simp only [embedOp, Matrix.of_apply, if_neg h1, if_pos he, if_neg hw]
    · simp only [embedOp, Matrix.of_apply, if_neg h1, if_neg he]

lemma instrApp_mapInstr {m n : ℕ} (e : Fin m ↪ Fin n) (g : Instr m) :
    embedOp (instrApp (mapInstr e g)).gate.mat (instrApp (mapInstr e g)).wires =
      embedOp (embedOp (instrApp g).gate.mat (instrApp g).wires) e := by
  cases g with
  | h i => rw [embedOp_embedOp]; rfl
  | s i => rw [embedOp_embedOp]; rfl
  | t i => rw [embedOp_embedOp]; rfl
  | x i => rw [embedOp_embedOp]; rfl
  | cnot i j hij =>
      rw [embedOp_embedOp]
      have hw : wire2 (e i) (e j) (fun h => hij (e.injective h)) = (wire2 i j hij).trans e := by
        ext a; fin_cases a <;> rfl
      dsimp only [mapInstr, instrApp]
      congr 1

lemma circUnitary_mapCirc {m n : ℕ} (e : Fin m ↪ Fin n) (c : List (Instr m)) :
    circUnitary (mapCirc e c) = embedOp (circUnitary c) e := by
  induction c with
  | nil => simp [mapCirc, circUnitary_nil, embedOp_one]
  | cons g gs ih =>
      simp only [mapCirc, List.map_cons]
      rw [circUnitary_cons]
      change circUnitary (mapCirc e gs) * _ = _
      rw [ih, instrApp_mapInstr, circUnitary_cons, ← embedOp_mul]

lemma euclid_sum_ofLp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) (y : ι) :
    (∑ k ∈ s, f k).ofLp y = ∑ k ∈ s, (f k).ofLp y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
/-! ### Part 2a: Elementary Gate Actions, Toffoli (`ccx3`) -/

lemma act_embed1_ket {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (q : Qubits n) :
    act (embedOp (mat1 M) (wire1 i)) (ket q) =
      (M false (q i)) • ket (Function.update q i false) +
      (M true (q i)) • ket (Function.update q i true) := by
  rw [act_ket]
  let s : Finset (Qubits n) := {Function.update q i false, Function.update q i true}
  have hne : Function.update q i false ≠ Function.update q i true := by
    intro h; have := congrFun h i; simp at this
  have hrest : ∀ y ∈ (Finset.univ : Finset (Qubits n)), y ∉ s →
      embedOp (mat1 M) (wire1 i) y q • ket y = 0 := by
    intro y _ hy
    have hy0 : y ≠ Function.update q i false := fun h => hy (by simp [s, h])
    have hy1 : y ≠ Function.update q i true := fun h => hy (by simp [s, h])
    have hnot : ¬ ∀ a ∉ Set.range (wire1 i), y a = q a := by
      intro ha
      cases hqi : y i
      · apply hy0; funext a; by_cases hai : a = i
        · subst hai; simp [hqi]
        · simp [hai, ha a (fun ⟨_, hk⟩ => hai hk.symm)]
      · apply hy1; funext a; by_cases hai : a = i
        · subst hai; simp [hqi]
        · simp [hai, ha a (fun ⟨_, hk⟩ => hai hk.symm)]
    simp only [embedOp, Matrix.of_apply, if_neg hnot, zero_smul]
  rw [← Finset.sum_subset (Finset.subset_univ s) hrest, Finset.sum_pair hne]
  have hout0 : ∀ a ∉ Set.range (wire1 i), Function.update q i false a = q a := by
    intro a ha; have hai : a ≠ i := fun h => ha ⟨0, h.symm⟩; simp [hai]
  have hout1 : ∀ a ∉ Set.range (wire1 i), Function.update q i true a = q a := by
    intro a ha; have hai : a ≠ i := fun h => ha ⟨0, h.symm⟩; simp [hai]
  have hw0 : (wire1 i) 0 = i := rfl
  simp only [embedOp, Matrix.of_apply]
  rw [if_pos hout0, if_pos hout1]
  simp only [mat1, Matrix.submatrix_apply, Function.comp_apply, hw0, Function.update_self]

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        (ket (Function.update q i false) + (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  rw [circUnitary_cons, circUnitary_nil, one_mul]
  change act (embedOp (mat1 hadamard) (wire1 i)) (ket q) = _
  rw [act_embed1_ket]
  cases hqi : q i <;> simp [hadamard, smul_add]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  rw [circUnitary_cons, circUnitary_nil, one_mul]
  change act (embedOp (mat1 phaseS) (wire1 i)) (ket q) = _
  rw [act_embed1_ket]
  cases hqi : q i
  · have hupd : Function.update q i false = q := by
      funext a; by_cases hai : a = i <;> simp [hai, hqi]
    simp [phaseS, hupd]
  · have hupd : Function.update q i true = q := by
      funext a; by_cases hai : a = i <;> simp [hai, hqi]
    simp [phaseS, hupd]

end SortToolbox.Engine

end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace SortToolbox
section Part5_PolyHelpers
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

@[fun_prop] theorem nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩
@[fun_prop] theorem list_reverse {α : Type} [Coding α] [Inhabited α] :
    Poly (List.reverse : List α → List α) := ⟨PolyProgram.listReverse enc default⟩
@[fun_prop] theorem list_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem list_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem word_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩
@[fun_prop] theorem nat_asList_poly : Poly Nat.bits := ⟨PolyProgram.natAsList⟩
@[fun_prop] theorem nat_add : Poly (fun x : ℕ × ℕ => x.1 + x.2) := ⟨PolyProgram.natAdd⟩
@[fun_prop] theorem nat_sub : Poly (fun x : ℕ × ℕ => x.1 - x.2) := ⟨PolyProgram.natSub⟩
@[fun_prop] theorem nat_mul : Poly (fun x : ℕ × ℕ => x.1 * x.2) := ⟨PolyProgram.natMul⟩
@[fun_prop] theorem nat_lt : Poly (fun x : ℕ × ℕ => decide (x.1 < x.2)) := ⟨PolyProgram.natLT⟩
@[fun_prop] theorem nat_eq : Poly (fun x : ℕ × ℕ => decide (x.1 = x.2)) := ⟨PolyProgram.natEQ⟩

@[fun_prop] theorem nat_lt_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Poly.comp nat_lt (Poly.pair hf hg)

@[fun_prop] theorem nat_le_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have h : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x; by_cases hlt : f x ≤ g x
    · simp [hlt, not_lt.mpr hlt]
    · simp [hlt, not_le.mp hlt]
  rw [h]; exact Poly.comp Poly.bool_not (nat_lt_comp hg hf)

@[fun_prop] theorem nat_eq_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Poly.comp nat_eq (Poly.pair hf hg)

@[fun_prop] theorem list_cons {α : Type} [Coding α] :
    Poly (fun x : α × List α => x.1 :: x.2) := ⟨PolyProgram.listCons enc⟩

@[fun_prop] theorem list_headD {α : Type} [Coding α] [Inhabited α] :
    Poly (fun xs : List α => xs.head?.getD default) := ⟨PolyProgram.listHead enc default⟩

@[fun_prop] theorem list_isEmpty {α : Type} [Coding α] :
    Poly (fun xs : List α => xs.isEmpty) := ⟨PolyProgram.listIsEmpty enc⟩

@[fun_prop] theorem bool_and : Poly (fun x : Bool × Bool => x.1 && x.2) := ⟨PolyProgram.boolAnd⟩
@[fun_prop] theorem bool_or : Poly (fun x : Bool × Bool => x.1 || x.2) := ⟨PolyProgram.boolOr⟩

@[fun_prop] theorem list_cons_comp {α β : Type} [Coding α] [Coding β] {a : α → β} {xs : α → List β}
    (ha : Poly a) (hxs : Poly xs) : Poly (fun x => a x :: xs x) :=
  Poly.comp list_cons (Poly.pair ha hxs)

@[fun_prop] theorem list_take_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) :
    Poly (fun x => (xs x).take (n x)) :=
  Poly.comp list_take (Poly.pair hxs hn)

@[fun_prop] theorem list_drop_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) :
    Poly (fun x => (xs x).drop (n x)) :=
  Poly.comp list_drop (Poly.pair hxs hn)

@[fun_prop] theorem list_reverse_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) :
    Poly (fun x => (xs x).reverse) :=
  Poly.comp list_reverse hxs

@[fun_prop] theorem nat_add_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp nat_add (Poly.pair hf hg)

@[fun_prop] theorem nat_sub_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp nat_sub (Poly.pair hf hg)

@[fun_prop] theorem nat_mul_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp nat_mul (Poly.pair hf hg)

def pow2Cap (capList : List Bool) (m : ℕ) : ℕ :=
  (capList.take m).foldl (fun acc _ => 2 * acc) 1

noncomputable def pow2FoldProg :
    PolyProgram (encodePair (encodeList encodeBool) Nat.bits) Nat.bits
      (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) := by
  have hstep : Poly (fun x : ℕ × Bool => 2 * x.1) := by fun_prop
  refine PolyProgram.listFoldLinear hstep.program false 5 (fun n b => ?_)
  change (2 * n).bits.length ≤ n.bits.length + 5 * (2 * (enc b).length + 1)
  have hle : (2 * n).bits.length ≤ n.bits.length + 1 := by
    have : 2 * n = n + n := by omega
    rw [this]; have := NatBinary.add_length n n; omega
  have hb : (enc b).length = 1 := rfl
  omega

@[fun_prop] theorem pow2Fold_poly :
    Poly (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) :=
  ⟨pow2FoldProg⟩

@[fun_prop] theorem pow2Fold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ} (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (fun acc _ => 2 * acc) (init x)) :=
  Poly.comp pow2Fold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem pow2Cap_poly : Poly (fun x : List Bool × ℕ => pow2Cap x.1 x.2) := by
  unfold pow2Cap; fun_prop

lemma pow2Cap_eq {capList : List Bool} {m : ℕ} (hm : m ≤ capList.length) :
    pow2Cap capList m = 2 ^ m := by
  have hlen : (capList.take m).length = m := List.length_take_of_le hm
  have hfold : ∀ ls : List Bool, ∀ acc : ℕ,
      ls.foldl (fun a _ => 2 * a) acc = acc * 2 ^ ls.length := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons _ ls ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons, ih, pow_succ']
        ring
  unfold pow2Cap
  rw [hfold, hlen, one_mul]
@[fun_prop] theorem nat_div_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x / g x) := Poly.comp nat_div (Poly.pair hf hg)
@[fun_prop] theorem nat_mod_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x % g x) := Poly.comp nat_mod (Poly.pair hf hg)
@[fun_prop] theorem nat_asList_comp {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => (f x).bits) := Poly.comp nat_asList_poly hf
@[fun_prop] theorem bool_and_comp {α : Type} [Coding α] {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Poly.comp bool_and (Poly.pair hf hg)
@[fun_prop] theorem bool_or_comp {α : Type} [Coding α] {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x || g x) := Poly.comp bool_or (Poly.pair hf hg)
@[fun_prop] theorem bool_not_comp {α : Type} [Coding α] {f : α → Bool} (hf : Poly f) :
    Poly (fun x => !(f x)) := Poly.comp Poly.bool_not hf
@[fun_prop] theorem list_tail_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).tail) :=
  Poly.comp (Poly.list_tail (α := β)) hxs
@[fun_prop] theorem list_isEmpty_comp {α β : Type} [Coding α] [Coding β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).isEmpty) :=
  Poly.comp (list_isEmpty (α := β)) hxs
@[fun_prop] theorem list_length_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).length) :=
  Poly.comp (Poly.list_length (α := β)) hxs
@[fun_prop] theorem list_append_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs ys : α → List β} (hxs : Poly xs) (hys : Poly ys) : Poly (fun x => xs x ++ ys x) :=
  Poly.comp (Poly.list_append (α := β)) (Poly.pair hxs hys)
@[fun_prop] theorem list_headD_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).head?.getD default) :=
  Poly.comp (list_headD (α := β)) hxs
@[fun_prop] theorem nat_max_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => max (f x) (g x)) := by
  have h : (fun x => max (f x) (g x)) = fun x => if decide (f x ≤ g x) then g x else f x := by
    funext x
    by_cases hle : f x ≤ g x
    · simp [hle]
    · simp [hle, Nat.le_of_not_ge hle]
  rw [h]
  exact Poly.ite (nat_le_comp hf hg) hg hf
@[fun_prop] theorem pow2Cap_poly_comp {α : Type} [Coding α]
    {cs : α → List Bool} {m : α → ℕ} (hcs : Poly cs) (hm : Poly m) :
    Poly (fun x => pow2Cap (cs x) (m x)) := by
  change Poly (fun x => (fun p : List Bool × ℕ => pow2Cap p.1 p.2) (cs x, m x))
  exact Automatic.Poly.comp (f := fun p : List Bool × ℕ => pow2Cap p.1 p.2) pow2Cap_poly (Automatic.Poly.pair hcs hm)

end Part5_PolyHelpers
section Part5b
open Engine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

abbrev RawInstr := ℕ × ℕ × ℕ

def rawOfInstr {m : ℕ} : Instr m → RawInstr
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

def encNatCap (cap : List Bool) (k : ℕ) : List Bool :=
  (cap.take k).map (fun _ => true) ++ [false]

@[fun_prop] theorem encNatCap_poly :
    Poly (fun x : List Bool × ℕ => encNatCap x.1 x.2) := by
  unfold encNatCap; fun_prop
attribute [irreducible] encNatCap
@[fun_prop] theorem encNatCap_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {k : α → ℕ} (hc : Poly cap) (hk : Poly k) :
    Poly (fun x => encNatCap (cap x) (k x)) :=
  Poly.comp (f := fun p : List Bool × ℕ => encNatCap p.1 p.2) encNatCap_poly (Poly.pair hc hk)

lemma encNatCap_eq (cap : List Bool) (k : ℕ) (hk : k ≤ cap.length) :
    encNatCap cap k = encNat k := by
  unfold encNatCap encNat
  rw [List.map_const', List.length_take_of_le hk]

def encRawInstrP (cap : List Bool) (g : RawInstr) : List Bool :=
  if g.1 = 0 then encNatCap cap 0 ++ encNatCap cap g.2.1
  else if g.1 = 1 then encNatCap cap 1 ++ encNatCap cap g.2.1
  else if g.1 = 2 then encNatCap cap 2 ++ encNatCap cap g.2.1
  else if g.1 = 3 then encNatCap cap 3 ++ encNatCap cap g.2.1
  else encNatCap cap 4 ++ encNatCap cap g.2.1 ++ encNatCap cap g.2.2

@[fun_prop] theorem encRawInstrP_poly :
    Poly (fun x : List Bool × RawInstr => encRawInstrP x.1 x.2) := by
  unfold encRawInstrP; fun_prop
attribute [irreducible] encRawInstrP
@[fun_prop] theorem encRawInstrP_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {g : α → RawInstr} (hc : Poly cap) (hg : Poly g) :
    Poly (fun x => encRawInstrP (cap x) (g x)) :=
  Poly.comp (f := fun p : List Bool × RawInstr => encRawInstrP p.1 p.2) encRawInstrP_poly (Poly.pair hc hg)

lemma encRawInstrP_eq {m : ℕ} (cap : List Bool) (hm : m + 4 ≤ cap.length) (ι : Instr m) :
    encRawInstrP cap (rawOfInstr ι) = encInstr ι := by
  cases ι with
  | h i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (0 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | s i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (1 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | t i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (2 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | x i => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (3 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega]
  | cnot i j _ => simp [encRawInstrP, rawOfInstr, encInstr, encNatCap_eq,
      show (4 : ℕ) ≤ cap.length by omega, show i.val ≤ cap.length by omega, show j.val ≤ cap.length by omega]

def encRawLayerP (cap : List Bool) (gs : List RawInstr) : List Bool :=
  encNatCap cap gs.length ++ gs.flatMap (encRawInstrP cap)

@[fun_prop] theorem encRawLayerP_poly :
    Poly (fun x : List Bool × List RawInstr => encRawLayerP x.1 x.2) := by
  unfold encRawLayerP
  have hf : Poly (fun x : List Bool × List RawInstr => x.2.flatMap (encRawInstrP x.1)) :=
    Poly.list_flatMap (f := fun (x : List Bool × List RawInstr) (g : RawInstr) => encRawInstrP x.1 g)
      (by fun_prop) Poly.snd
  fun_prop
attribute [irreducible] encRawLayerP
@[fun_prop] theorem encRawLayerP_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {gs : α → List RawInstr} (hc : Poly cap) (hgs : Poly gs) :
    Poly (fun x => encRawLayerP (cap x) (gs x)) :=
  Poly.comp (f := fun p : List Bool × List RawInstr => encRawLayerP p.1 p.2) encRawLayerP_poly (Poly.pair hc hgs)

lemma encRawLayerP_eq {m : ℕ} (cap : List Bool) (hm : m + 4 ≤ cap.length) (c : List (Instr m))
    (hc : c.length ≤ cap.length) :
    encRawLayerP cap (c.map rawOfInstr) = encLayer c := by
  have hflat : ((c.map rawOfInstr).flatMap (encRawInstrP cap)) = (c.map encInstr).flatten := by
    induction c with
    | nil => simp
    | cons ι c ih =>
        simp [List.map_cons, List.flatMap_cons, List.flatten_cons, encRawInstrP_eq cap hm ι,
          ih (by simp at hc; omega)]
  unfold encRawLayerP encLayer encStr
  rw [List.length_map, List.length_map, encNatCap_eq cap c.length hc, hflat]

def rangeCap (cap : List Bool) (m : ℕ) : List ℕ :=
  List.range (cap.take m).length

@[fun_prop] theorem rangeCap_poly : Poly (fun x : List Bool × ℕ => rangeCap x.1 x.2) := by
  unfold rangeCap
  exact Poly.comp (f := fun xs : List Bool => List.range xs.length) Poly.list_indices (by fun_prop)
attribute [irreducible] rangeCap
@[fun_prop] theorem rangeCap_poly_comp {α : Type} [Coding α]
    {cap : α → List Bool} {m : α → ℕ} (hc : Poly cap) (hm : Poly m) :
    Poly (fun x => rangeCap (cap x) (m x)) :=
  Poly.comp (f := fun p : List Bool × ℕ => rangeCap p.1 p.2) rangeCap_poly (Poly.pair hc hm)

lemma rangeCap_eq (cap : List Bool) (m : ℕ) (hm : m ≤ cap.length) :
    rangeCap cap m = List.range m := by
  unfold rangeCap; rw [List.length_take_of_le hm]


end Part5b
end SortToolbox

end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace SortToolbox.Fields

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => exact Nat.two_pow_pos k
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; exact Nat.two_pow_pos k
      · have hb_ne : ¬ (n = 0 ∧ b = false) := by rintro ⟨rfl, rfl⟩; simp [Nat.bit] at hn0
        have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        rw [hbits, List.length_cons] at h
        cases k with
        | zero => omega
        | succ k =>
          have hn : n < 2 ^ k := ih (by omega)
          rw [Nat.pow_succ', Nat.bit_val]
          cases b <;> simp <;> omega
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => simp
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; simp
      · have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        cases k with
        | zero => rw [Nat.pow_zero] at h; exact absurd (Nat.lt_one_iff.mp h) hn0
        | succ k =>
          rw [hbits, List.length_cons]
          have hn : n < 2 ^ k := by
            rw [Nat.pow_succ', Nat.bit_val] at h
            cases b <;> simp at h <;> omega
          have := ih hn
          omega

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  rw [hd, List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun a ha => by rw [List.mem_range] at ha; exact decide_eq_true ha
  have h2 : ((List.range d).map (fun j => n + j)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; simp
  rw [h1, h2, List.append_nil]

def decodeBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeBits bs

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [decodeBits]
  | bit b n ih =>
    by_cases h0 : Nat.bit b n = 0
    · have hb : b = false := by cases b <;> [rfl; exact absurd h0 (by simp [Nat.bit])]
      subst hb; simp at h0; subst h0; simp [decodeBits]
    · rw [Nat.bits_append_bit n b (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
      simp only [decodeBits, ih, Nat.bit_val]
      cases b <;> simp <;> ring

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

lemma poly_natAdd_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x + b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair ha hb)

lemma poly_natSub_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x - b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair ha hb)

lemma poly_natMul_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x * b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair ha hb)

lemma poly_boolAnd_comp {α : Type} [Automatic.Coding α] {a b : α → Bool}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x && b x) :=
  Automatic.Poly.comp Automatic.Poly.bool_and (Automatic.Poly.pair ha hb)

lemma poly_boolNot_comp {α : Type} [Automatic.Coding α] {a : α → Bool}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x => !a x) :=
  Automatic.Poly.comp Automatic.Poly.bool_not ha

lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩; exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

lemma decodeBits_eq_foldl (bs : List Bool) :
    decodeBits bs = bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [decodeBits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    cases b <;> simp <;> ring

lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) :=
    poly_natAdd_comp
      (poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst)
      (Automatic.Poly.ite Automatic.Poly.snd (Automatic.Poly.const 1) (Automatic.Poly.const 0))
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  rcases poly_listReverse (α := Bool) with ⟨Prev⟩
  rcases (Automatic.Poly.const (0 : ℕ) : Automatic.Poly fun _ : List Bool => (0 : ℕ)) with ⟨P0⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr decodeBits (fun bs => (decodeBits_eq_foldl bs).symm)⟩

lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool}
    (hbs : Automatic.Poly bs) : Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (natBits_length_le_iff.mp le_rfl) (natBits_length_le_iff.mp le_rfl)

lemma poly_prodList : Automatic.Poly prodList := by
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases (Automatic.Poly.nat_mul : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2)) with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    exact (natBits_mul_length_le b a).trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  rcases (Automatic.Poly.identity : Automatic.Poly (fun as : List ℕ => as)) with ⟨Pid⟩
  rcases (Automatic.Poly.const (1 : ℕ) : Automatic.Poly (fun _ : List ℕ => (1 : ℕ))) with ⟨P1⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ}
    (has : Automatic.Poly as) : Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ acc, (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := fun acc => by
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, flatMap_pair_length]

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_even m.bits j hj)

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_odd m.bits j hj)

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

lemma poly_binEndAfter_pair :
    Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && !Nat.bodd x.2 && !x.1.1[x.2]?.getD false) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd)))
      (poly_boolNot_comp
        (Automatic.Poly.list_getD_comp false
          (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
  exact Automatic.Poly.list_head_comp 0 (Automatic.Poly.list_filter hpred hidx)

lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

lemma poly_parseBinFrom_pair :
    Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && decide (x.2 < binEndAfter x.1.1 x.1.2) && Nat.bodd x.2) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (Automatic.Poly.nat_lt_comp Automatic.Poly.snd
          (poly_binEndAfter_comp
            (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst)
            (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))))
      (poly_natBodd_comp Automatic.Poly.snd)
  have hget : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ => x.1.1[x.2]?.getD false) :=
    Automatic.Poly.list_getD_comp false
      (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd
  exact poly_decodeBits_comp (Automatic.Poly.list_map hget (Automatic.Poly.list_filter hpred hidx))

lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]; rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩; unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *; have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe, Bool.false_xor] at hadd; rw [← hadd]; simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) :=
        List.filter_congr fun i hi => by rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, show 2 * s ≤ 2 * s + 2 * k + 1 by omega, show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left (by rw [encBin_length]; omega)]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0

def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0

def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)

def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))

def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length

lemma poly_pRaw : Automatic.Poly pRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_pEndRaw : Automatic.Poly pEndRaw :=
  poly_binEndAfter_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_rRaw : Automatic.Poly rRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity
    (poly_natAdd_comp poly_pEndRaw (Automatic.Poly.const 2))

lemma poly_qRaw : Automatic.Poly qRaw := by
  unfold qRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  exact poly_prodList_comp (Automatic.Poly.list_map (Automatic.Poly.comp poly_pRaw Automatic.Poly.fst) hfilt)

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

lemma pRaw_encData (D : FieldData) (k : ℕ) : pRaw (D.encData ++ encNat k) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (k : ℕ) : pEndRaw (D.encData ++ encNat k) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (k : ℕ) : rRaw (D.encData ++ encNat k) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw; rw [pEndRaw_encData]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ encNat k = encBin D.p ++ encBin D.r ++ (suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ encNat k) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (k : ℕ) : qRaw (D.encData ++ encNat k) = D.q := by
  unfold qRaw; rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]; rfl

lemma labWRaw_encData (D : FieldData) (k : ℕ) : labWRaw (D.encData ++ encNat k) = D.labW := by
  unfold labWRaw; rw [qRaw_encData]
  have hq : 2 ≤ D.q := D.one_lt_q
  have h4 : 4 ≤ D.q * D.q := Nat.mul_le_mul hq hq
  have hle : D.labW ≤ (D.q * D.q - 1).bits.length := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide), sq]
    have hlt := natBits_length_le_iff.mp (le_refl (D.q * D.q - 1).bits.length)
    omega
  have hge : (D.q * D.q - 1).bits.length ≤ D.labW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (D.q ^ 2)
    change D.q ^ 2 ≤ 2 ^ D.labW at hp
    rw [sq] at hp; omega
  omega
def tape (xs : Str) := (qRaw xs*qRaw xs-1).bits

lemma tape_width (D : FieldData) (k : ℕ) : (tape (D.encData ++ encNat k)).length = D.labW :=
  labWRaw_encData D k

lemma tape_pt : Automatic.Poly tape := by
  apply poly_natBits_comp
  exact poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)

end SortToolbox.Fields

end

noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
namespace SortToolbox
lemma flat_const {α β : Type} (a : List α) (b : List β) : (a.flatMap (fun _ => b)).length = a.length*b.length := by
  induction a with | nil => simp | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

end SortToolbox
namespace SortToolbox.Linear
@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

end SortToolbox.Linear
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace ZeroWordCircuit

def unaryPow (l : List Bool) : ℕ → List Bool
  | 0 => [false]
  | e+1 => l.flatMap fun _ => unaryPow l e

lemma unaryPow_len (l : List Bool) (e : ℕ) : (unaryPow l e).length=l.length^e := by
  induction e with
  | zero => simp [unaryPow]
  | succ e ih => rw [unaryPow,flat_const,ih,pow_succ']

lemma unaryPow_pt {α : Type} [Coding α] {l : α → List Bool} (hl : Poly l) (e : ℕ) :
    Poly (fun a => unaryPow (l a) e) := by
  induction e with
  | zero => exact Automatic.Poly.const [false]
  | succ e ih =>
    exact Poly.list_flatMap (f := fun x (_ : Bool) => unaryPow (l x) e) (Poly.comp ih Poly.fst) hl

def wordTape (c : ℕ) (xs : Str) := unaryPow (false :: false :: Fields.tape xs) (c+2)

lemma wordTape_len (D : FieldData) (c k : ℕ) :
    (wordTape c (D.encData++encNat k)).length = suffixWidth D c := by
  simp [wordTape,unaryPow_len,Fields.tape_width,suffixWidth]

lemma wordTape_pt (c : ℕ) : Poly (wordTape c) :=
  unaryPow_pt (list_cons_comp (Automatic.Poly.const false) (list_cons_comp (Automatic.Poly.const false) Fields.tape_pt)) _

end ZeroWordCircuit

end

set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.FieldData GL2QFT.Circuits.Exceptional
  GL2QFT.Supplement GL2QFT.Supplement.AGammaGates QAlgorithms
open scoped Matrix ComplexConjugate
namespace ExceptionalAmplification

private lemma finrank_fq (D : FieldData) : Module.finrank (ZMod D.p) D.Fq = D.r := by
  have h := (AdjoinRoot.powerBasis' D.f_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.f_deg] at h

private lemma finrank_fq2 (D : FieldData) : Module.finrank D.Fq D.Fq2 = 2 := by
  have h := (AdjoinRoot.powerBasis' D.F_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.F_deg] at h

private lemma card_fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod D.p) (V := D.Fq),
    Nat.card_zmod, finrank_fq, FieldData.q]

private lemma natCard_fq (D : FieldData) : Nat.card D.Fq = D.q := by
  rw [← Fintype.card_eq_nat_card, card_fq]

private lemma algebraMap_nrm (D : FieldData) (z : D.Fq2) :
    algebraMap D.Fq D.Fq2 (D.nrm z) = z ^ (D.q + 1) := by
  have h := FiniteField.algebraMap_norm_eq_pow_sum D.Fq D.Fq2 z
  rw [finrank_fq2, natCard_fq, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [FieldData.nrm, add_comm] using h

private lemma algebraMap_gen (D : FieldData) :
    algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  simpa [FieldData.gen, FieldData.nrm] using algebraMap_nrm D D.h

private lemma orderOf_gen (D : FieldData) : orderOf D.gen = D.q - 1 := by
  have hinj : Function.Injective (algebraMap D.Fq D.Fq2) :=
    FaithfulSMul.algebraMap_injective D.Fq D.Fq2
  have h1 : orderOf D.gen = orderOf ((algebraMap D.Fq D.Fq2).toMonoidHom D.gen) :=
    (orderOf_injective (algebraMap D.Fq D.Fq2).toMonoidHom hinj D.gen).symm
  rw [h1, RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_mk]
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = D.q - 1
  rw [algebraMap_gen, orderOf_pow' D.h (by omega), D.h_order]
  change (D.q ^ 2 - 1) / Nat.gcd (D.q ^ 2 - 1) (D.q + 1) = D.q - 1
  have hfac : D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
    have hq := D.one_lt_q
    zify [hq.le, show 1 ≤ D.q ^ 2 by nlinarith]
    ring
  rw [hfac, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by omega)]

private lemma gen_ne_zero (D : FieldData) : D.gen ≠ 0 := by
  intro hz
  have h1 := orderOf_gen D
  rw [hz, orderOf_zero] at h1
  have hq := D.one_lt_q
  omega

private lemma exists_gen_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    ∃ n : ℕ, D.gen ^ n = x := by
  let gu : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)
  let xu : D.Fqˣ := Units.mk0 x hx
  have hord : orderOf gu = D.q - 1 := by
    rw [← orderOf_units, show (gu : D.Fq) = D.gen from rfl, orderOf_gen]
  have hcard : Nat.card D.Fqˣ = D.q - 1 := by
    rw [Nat.card_units, natCard_fq]
  have htop : Subgroup.zpowers gu = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  have hmem : xu ∈ Subgroup.zpowers gu := htop ▸ Subgroup.mem_top xu
  obtain ⟨k, hk⟩ := hmem
  have hq : 1 < D.q := D.one_lt_q
  have hpos : (0 : ℤ) < orderOf gu := by rw [hord]; omega
  let m : ℕ := Int.toNat (k % (orderOf gu : ℤ))
  have hm : (m : ℤ) = k % (orderOf gu : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
  refine ⟨m, ?_⟩
  have hn : gu ^ m = xu := by
    rw [← zpow_natCast, hm]
    calc gu ^ (k % (orderOf gu : ℤ))
        = gu ^ (k % (orderOf gu : ℤ)) * (gu ^ (orderOf gu : ℤ)) ^ (k / (orderOf gu : ℤ)) := by
            rw [zpow_natCast, pow_orderOf_eq_one gu, one_zpow, mul_one]
      _ = gu ^ (k % (orderOf gu : ℤ) + (orderOf gu : ℤ) * (k / (orderOf gu : ℤ))) := by
            rw [← zpow_mul, ← zpow_add]
      _ = gu ^ k := by rw [Int.emod_add_mul_ediv]
      _ = xu := hk
  exact congrArg Units.val hn

private lemma gen_pow_dlog (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    D.gen ^ D.dlog x = x := by
  have h := exists_gen_pow D hx
  simpa [FieldData.dlog, dif_pos h] using Nat.find_spec h

private lemma dlog_modEq_of_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) {n : ℕ}
    (hn : D.gen ^ n = x) : D.dlog x ≡ n [MOD (D.q - 1)] := by
  let gu : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)
  have hpow : gu ^ D.dlog x = gu ^ n := by
    ext; simp [gu, gen_pow_dlog D hx, hn]
  have hord : orderOf gu = D.q - 1 := by
    rw [← orderOf_units, show (gu : D.Fq) = D.gen from rfl, orderOf_gen]
  rwa [pow_eq_pow_iff_modEq, hord] at hpow

private lemma dlog_one (D : FieldData) : D.dlog 1 = 0 := by
  have h := exists_gen_pow D (one_ne_zero : (1 : D.Fq) ≠ 0)
  simp only [FieldData.dlog, dif_pos h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h (pow_zero D.gen))

private lemma exp_two_pi_I_div_eq_of_modEq {n a b : ℕ} (hn : n ≠ 0) (h : a ≡ b [MOD n]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp h
  have hbc : (b : ℂ) = (a : ℂ) + (k : ℂ) * (n : ℂ) := by
    have := congrArg (fun t : ℤ => (t : ℂ)) hk
    push_cast at this
    linear_combination this
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-k, ?_⟩
  rw [hbc]
  field_simp
  push_cast
  ring

private lemma chi_zero_right (D : FieldData) (α : D.Lab) : D.chi α 0 = 0 := by
  simp [FieldData.chi]

private lemma chi_one_right (D : FieldData) (α : D.Lab) : D.chi α 1 = 1 := by
  simp [FieldData.chi, dlog_one]

private lemma chi_mul (D : FieldData) (α : D.Lab) (x y : D.Fq) :
    D.chi α (x * y) = D.chi α x * D.chi α y := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero_right]
  by_cases hy : y = 0
  · subst hy; simp [chi_zero_right]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [FieldData.chi, if_neg hx, if_neg hy, if_neg hxy, ← Complex.exp_add]
  have hmod : D.dlog (x * y) ≡ D.dlog x + D.dlog y [MOD (D.q - 1)] :=
    dlog_modEq_of_pow D hxy (by rw [pow_add, gen_pow_dlog D hx, gen_pow_dlog D hy])
  have hmod' : α.val * D.dlog (x * y) ≡ α.val * D.dlog x + α.val * D.dlog y [MOD (D.q - 1)] := by
    simpa [mul_add] using hmod.mul_left α.val
  have hq : D.q - 1 ≠ 0 := by have := D.one_lt_q; omega
  rw [exp_two_pi_I_div_eq_of_modEq hq hmod']
  congr 1
  push_cast
  ring

private lemma chi_neg_one_sq (D : FieldData) (α : D.Lab) :
    D.chi α (-1) ^ 2 = 1 := by
  rw [sq, ← chi_mul, neg_mul_neg, one_mul, chi_one_right]

private lemma eO_apply {D : FieldData} {U : Type} (μ μ' : D.Irr ⊕ U) :
    eO D μ μ' = if μ' = μ then 1 else 0 := by
  simp [eO]

private lemma dotProduct_star_d (D : FieldData) (U : Type) [Fintype U]
    (α : D.Lab) (v : D.Irr ⊕ U → ℂ) :
    star (eO D (.inl (.inl α))) ⬝ᵥ v = v (.inl (.inl α)) := by
  simp only [dotProduct, Pi.star_apply]
  refine (Finset.sum_eq_single (.inl (.inl α)) ?_
    (fun h => False.elim (h (Finset.mem_univ _)))).trans ?_
  · intro o _ ho
    simp [eO_apply, ho]
  · simp [eO_apply]

private lemma dotProduct_star_a_d (D : FieldData) (γ : D.Lab) (U : Type) [Fintype U]
    (α' α : D.Lab) :
    star (fun o => AGammaExt D γ U o (some α')) ⬝ᵥ eO D (.inl (.inl α)) = 0 := by
  simp only [dotProduct, Pi.star_apply]
  refine (Finset.sum_eq_single (.inl (.inl α)) ?_
    (fun h => False.elim (h (Finset.mem_univ _)))).trans ?_
  · intro o _ ho
    simp [eO_apply, ho]
  · simp [AGammaExt, FieldData.AGamma, Matrix.of_apply]

private lemma dotProduct_star_d_a (D : FieldData) (γ : D.Lab) (U : Type) [Fintype U]
    (α' α : D.Lab) :
    star (eO D (.inl (.inl α'))) ⬝ᵥ (fun o => AGammaExt D γ U o (some α)) = 0 := by
  rw [dotProduct_star_d]
  simp [AGammaExt, FieldData.AGamma, Matrix.of_apply]

lemma coeffs (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    ((signed D α : ℝ) : ℂ) = D.chi α (-1) / (Real.sqrt D.q : ℂ) ∧
    (plus D α)^2 = (1+signed D α)/2 ∧ (minus D α)^2 = (1-signed D α)/2 ∧
    2*plus D α*minus D α = Real.sqrt (((D.q : ℝ)-1)/D.q) := by
  have hqR : 2 < (D.q : ℝ) := by exact_mod_cast hq
  have hsqr := Real.sq_sqrt (by positivity : (0:ℝ) ≤ D.q)
  have hroot : 1 ≤ Real.sqrt (D.q : ℝ) := by nlinarith [Real.sqrt_nonneg (D.q : ℝ)]
  have hroot0 : 0 < Real.sqrt (D.q : ℝ) := by linarith
  have hc := (sq_eq_one_iff.mp (chi_neg_one_sq D α))
  have hsign : ((signed D α : ℝ) : ℂ) = D.chi α (-1)/(Real.sqrt D.q : ℂ) := by
    rcases hc with h|h <;> simp [signed,h]
  have hbound : -1 ≤ signed D α ∧ signed D α ≤ 1 := by
    rcases hc with h|h <;> simp only [signed,h,Complex.one_re,Complex.neg_re] <;>
      constructor <;> first | apply (le_div_iff₀ hroot0).mpr; linarith | apply (div_le_iff₀ hroot0).mpr; linarith
  have hsq : (signed D α)^2*D.q=1 := by
    rcases hc with h|h <;> simp only [signed,h,Complex.one_re,Complex.neg_re,div_pow,hsqr] <;>
      field_simp
  have hp : (plus D α)^2=(1+signed D α)/2 := Real.sq_sqrt (by linarith [hbound.1])
  have hm : (minus D α)^2=(1-signed D α)/2 := Real.sq_sqrt (by linarith [hbound.2])
  refine ⟨hsign,hp,hm,?_⟩
  have hsc : (signed D α)^2 = 1/(D.q : ℝ) := (eq_div_iff (by linarith)).mpr hsq
  have hval : (2*plus D α*minus D α)^2 = ((D.q:ℝ)-1)/D.q := by
    rw [mul_pow,mul_pow,hp,hm]
    field_simp at hsc ⊢
    nlinarith
  have hnon : 0 ≤ 2*plus D α*minus D α := by unfold plus minus; positivity
  exact (Real.sqrt_sq hnon) ▸ congrArg Real.sqrt hval

lemma normal_gram (D : FieldData) (hq : 2 < D.q) (γ α β : D.Lab)
    (ha : 2*α=γ) (hb : 2*β=γ) :
    star (normal D γ α) ⬝ᵥ normal D γ β = if α=β then 1 else 0 := by
  have haa := excColumns_gram D hq γ α β ha hb
  have had : star (target D γ α) ⬝ᵥ det D β = 0 := dotProduct_star_a_d D γ D.Irr α β
  have hda : star (det D α) ⬝ᵥ target D γ β = 0 := dotProduct_star_d_a D γ D.Irr α β
  have hdd : star (det D α) ⬝ᵥ det D β = if α=β then 1 else 0 := by
    rw [det,dotProduct_star_d]; simp [det,eO,eq_comm]
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [normal,star_add,star_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    star_neg,hstar,smul_eq_mul,haa,had,hda,hdd]
  by_cases h : α=β
  · subst β
    obtain ⟨_,hp,hm,_⟩ := coeffs D hq α
    have hp1 : (plus D α)^2+(minus D α)^2=1 := by linarith
    simp [hstar]
    exact_mod_cast (by nlinarith [hp1] : plus D α*plus D α+minus D α*minus D α=1)
  · simp [h]

lemma four_le_labW (D : FieldData) (hq : 2 < D.q) : 4 ≤ D.labW := by
  by_contra h
  have hle : D.labW ≤ 3 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ 3 := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  nlinarith

lemma q_sq_le_two_pow_labW (D : FieldData) : D.q ^ 2 ≤ 2 ^ D.labW :=
  (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl

lemma packNat_inj {m W : ℕ} {v₁ v₂ : Fin m → ℕ}
    (h₁ : ∀ j, v₁ j < 2 ^ W) (h₂ : ∀ j, v₂ j < 2 ^ W)
    (heq : packNat m W v₁ = packNat m W v₂) : v₁ = v₂ := by
  funext j
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < W
  · have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
    have hidx : j.val * W + k < m * W := by
      have hj : j.val + 1 ≤ m := j.isLt
      calc j.val * W + k < j.val * W + W := Nat.add_lt_add_left hk _
        _ = (j.val + 1) * W := by ring
        _ ≤ m * W := Nat.mul_le_mul_right W hj
    have hbit := congrFun heq ⟨j.val * W + k, hidx⟩
    simp only [packNat] at hbit
    have hdiv : (j.val * W + k) / W = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hk, zero_add]
    have hmod : (j.val * W + k) % W = k := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
    simpa [hdiv, hmod] using hbit
  · have hk1 : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1' : v₁ j < 2 ^ k := lt_of_lt_of_le (h₁ j) hk1
    have h2' : v₂ j < 2 ^ k := lt_of_lt_of_le (h₂ j) hk1
    rw [Nat.testBit_lt_two_pow h1', Nat.testBit_lt_two_pow h2']

lemma irrFields_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.irrFields := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h1_lt_sq : 1 < D.q ^ 2 := by nlinarith
  haveI : NeZero (D.q ^ 2 - 1) := ⟨by omega⟩
  intro μ₁ μ₂ heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  cases μ₁ with
  | inl α₁ =>
    cases μ₂ with
    | inl α₂ => exact congrArg Sum.inl (ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1))
    | inr μ₂' =>
      cases μ₂' with
      | inl _ => simp [FieldData.irrFields] at h0
      | inr μ₂'' => cases μ₂'' <;> simp [FieldData.irrFields] at h0
  | inr μ₁' =>
    cases μ₁' with
    | inl α₁ =>
      cases μ₂ with
      | inl _ => simp [FieldData.irrFields] at h0
      | inr μ₂' =>
        cases μ₂' with
        | inl α₂ => exact congrArg (fun a => Sum.inr (Sum.inl a)) (ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1))
        | inr μ₂'' => cases μ₂'' <;> simp [FieldData.irrFields] at h0
    | inr μ₁'' =>
      cases μ₁'' with
      | inl ab₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl ab₂ =>
              have ha := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1)
              have hb := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h2)
              have hp : ab₁.1 = ab₂.1 := Prod.ext ha hb
              exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inl p))) (Subtype.ext hp)
            | inr _ => simp [FieldData.irrFields] at h0
      | inr k₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl _ => simp [FieldData.irrFields] at h0
            | inr k₂ =>
              have hk := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1)
              exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr k))) (Subtype.ext hk)

lemma irrFields_lt (D : FieldData) (hq : 2 < D.q) (μ : D.Irr) (i : Fin 3) :
    D.irrFields μ i < 2 ^ D.labW := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h1_lt_sq : 1 < D.q ^ 2 := by nlinarith
  haveI : NeZero (D.q ^ 2 - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hq2_lt : D.q ^ 2 - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  have hlab2_lt : ∀ k : D.Lab2, k.val < 2 ^ D.labW := fun k =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt k) hq2_lt) hpow
  have h4 : 4 ≤ D.labW := four_le_labW D hq
  have h3_lt : 3 < 2 ^ D.labW := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)
  cases μ with
  | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
  | inr μ' =>
    cases μ' with
    | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
    | inr μ'' =>
      cases μ'' with
      | inl ab => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
      | inr k => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab2_lt _

lemma gammaIrrCode_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.gammaIrrCode := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  intro ⟨γ₁, μ₁⟩ ⟨γ₂, μ₂⟩ heq
  have hv := packNat_inj (m := 4) (W := D.labW)
    (fun j => by fin_cases j <;> first | exact hlab_lt γ₁ | exact irrFields_lt D hq μ₁ 0 | exact irrFields_lt D hq μ₁ 1 | exact irrFields_lt D hq μ₁ 2)
    (fun j => by fin_cases j <;> first | exact hlab_lt γ₂ | exact irrFields_lt D hq μ₂ 0 | exact irrFields_lt D hq μ₂ 1 | exact irrFields_lt D hq μ₂ 2)
    heq
  have hγ : γ₁ = γ₂ := ZMod.val_injective _ (congrFun hv 0)
  have hμ : μ₁ = μ₂ := irrFields_inj D hq (funext fun i => by fin_cases i <;> first | exact congrFun hv 1 | exact congrFun hv 2 | exact congrFun hv 3)
  exact Prod.ext hγ hμ

lemma padTo_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (padTo n (m := m)) := by
  intro a b hab
  funext i
  have hi := congrFun hab ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  simpa [padTo, i.isLt] using hi

lemma input_fits (D : FieldData) (c : ℕ) : 4*D.labW+1 ≤ D.labW+suffixWidth D c := by
  have h := Nat.pow_le_pow_right (by omega : 0 < D.labW+2) (by omega : 2 ≤ c+2)
  unfold suffixWidth
  nlinarith [sq_nonneg (D.labW : ℤ)]

def incl (D : FieldData) (c : ℕ) (x : Reg D) : Ambient D c := (x.1,physical D c x.1 x.2)

lemma encoding (D : FieldData) (c : ℕ) (x : Reg D) :
    ambientCode D c (incl D c x) = padTo (D.labW+suffixWidth D c) (gammaExtCode D x) := by
  obtain ⟨γ,o⟩ := x
  refine funext (Fin.addCases (fun i => ?_) fun j => ?_)
  · simp only [ambientCode,appendCode,incl,Fin.append_left]
    have h₁ : i.val < 4*D.labW+1 := by have := i.isLt; omega
    have h₂ : i.val < 4*D.labW := by have := i.isLt; omega
    cases o <;> simp only [padTo,Fin.val_castAdd,dif_pos h₁,gammaExtCode]
    all_goals
      change _ = Fin.append _ _ (Fin.castAdd 1 (⟨i.val,h₂⟩ : Fin (4*D.labW)))
      rw [Fin.append_left]
      simp [gammaWord,FieldData.gammaIrrCode,packNat,Nat.div_eq_of_lt i.isLt,Nat.mod_eq_of_lt i.isLt]
  · simp [ambientCode,appendCode,incl,physical]

lemma ext_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective (gammaExtCode D) := by
  rintro ⟨γ,o⟩ ⟨δ,p⟩ h
  have bit (o : Out D) (γ : D.Lab) :
      gammaExtCode D (γ,o) (Fin.natAdd (4*D.labW) 0) = o.isRight := by
    cases o <;> simp [gammaExtCode]
  have hb := congrFun h (Fin.natAdd (4*D.labW) 0)
  rw [bit,bit] at hb
  cases o with
  | inl μ =>
    cases p with
    | inr ν => simp at hb
    | inl ν =>
      have hh : D.gammaIrrCode (γ,μ) = D.gammaIrrCode (δ,ν) := by
        funext i; simpa [gammaExtCode] using congrFun h (Fin.castAdd 1 i)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (gammaIrrCode_inj D hq hh)
      rfl
  | inr μ =>
    cases p with
    | inl ν => simp at hb
    | inr ν =>
      have hh : D.gammaIrrCode (γ,μ) = D.gammaIrrCode (δ,ν) := by
        funext i; simpa [gammaExtCode] using congrFun h (Fin.castAdd 1 i)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (gammaIrrCode_inj D hq hh)
      rfl

lemma incl_inj (D : FieldData) (hq : 2 < D.q) (c : ℕ) : Function.Injective (incl D c) := by
  intro x y h
  have he := congrArg (ambientCode D c) h
  rw [encoding,encoding] at he
  exact ext_inj D hq (padTo_injective (input_fits D c) he)

lemma phys_inj (D : FieldData) (hq : 2 < D.q) (c : ℕ) (γ : D.Lab) :
    Function.Injective (physical D c γ) := by
  intro o p h
  have hg := incl_inj D hq c (a₁ := (γ,o)) (a₂ := (γ,p)) (Prod.ext rfl h)
  exact congrArg Prod.snd hg

lemma conj_entry {n : ℕ} (F : Matrix (Qubits n) (Qubits n) ℂ) (hFF : F*Fᴴ=1)
    (i j : Qubits n) : ((F*(@zeroPhase n))*Fᴴ) i j =
      (1 : Matrix (Qubits n) (Qubits n) ℂ) i j -
      2*(F i (fun _ => false))*star (F j (fun _ => false)) := by
  classical
  let z : Qubits n := fun _ => false
  let E : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun k => if k=z then 1 else 0
  have he : @zeroPhase n = 1-(E+E) := by
    ext a b
    by_cases h : a=b
    · subst b; by_cases ha : a=(fun _ => false) <;> norm_num [zeroPhase,E,z,Matrix.diagonal_apply,Matrix.one_apply,ha]
    · simp [zeroPhase,E,Matrix.diagonal_apply,Matrix.one_apply,h]
  have houter : (F*E*Fᴴ) i j = F i z * star (F j z) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single z]
    · simp [E,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    · intro k _ hk; simp [E,Matrix.mul_diagonal,hk]
    · simp
  rw [he,mul_sub,mul_add,mul_one,sub_mul,add_mul,hFF,Matrix.sub_apply,Matrix.add_apply,houter]
  ring

def embedded {I Z : Type} [Fintype I] [DecidableEq Z] (f : I → Z) (w : I → ℂ) (z : Z) :=
  ∑ i, if f i=z then w i else 0

lemma embedded_at {I Z : Type} [Fintype I] [DecidableEq Z] (f : I → Z) (hf : Function.Injective f)
    (w : I → ℂ) (i : I) : embedded f w (f i)=w i := by
  classical
  unfold embedded
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hf.ne hj]
  · simp

lemma embedded_norm {I Z : Type} [Fintype I] [Fintype Z] [DecidableEq Z] (f : I → Z)
    (hf : Function.Injective f) (w : I → ℂ) :
    star (embedded f w) ⬝ᵥ embedded f w = star w ⬝ᵥ w := by
  classical
  change (∑ z, star (embedded f w z)*embedded f w z) = ∑ i, star (w i)*w i
  calc _ = ∑ z, ∑ i : I, if f i=z then star (w i)*w i else 0 := by
         refine Finset.sum_congr rfl fun z _ => ?_
         by_cases h : ∃ i, f i=z
         · obtain ⟨i,rfl⟩ := h
           rw [embedded_at f hf]
           exact (embedded_at f hf (fun j => star (w j)*w j) i).symm
         · push_neg at h; simp [embedded,h]
       _ = _ := by rw [Finset.sum_comm]; simp

lemma sign_sq (D : FieldData) (α : D.Lab) (o : Out D) : (columnSign D α o)^2=1 := by
  have hb (j : ℕ) : (signBit D j)^2=1 := by
    unfold signBit; split_ifs
    · norm_num
    · rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rcases o with (δ|δ|ab|k)|μ <;> simp [columnSign,mul_pow,hb]

lemma weight_norm (D : FieldData) (hd : 2 < D.q) (γ α : D.Lab) (ha : 2*α=γ) :
    star (fun o => (columnWeight D γ α o:ℂ)) ⬝ᵥ (fun o => (columnWeight D γ α o:ℂ)) = 1 := by
  have hn : star (normal D γ α) ⬝ᵥ normal D γ α=1 := by simpa using normal_gram D hd γ α α ha ha
  rw [← hn]
  apply Finset.sum_congr rfl
  intro i _
  have hs : (columnSign D α i:ℂ)^2=1 := by exact_mod_cast sign_sq D α i
  change star (columnWeight D γ α i:ℂ)*(columnWeight D γ α i:ℂ) = star (normal D γ α i)*normal D γ α i
  rw [excNormal_closedForm D hd γ α ha i]
  simp only [star_mul',Complex.conj_ofReal,Complex.star_def]
  linear_combination -(columnWeight D γ α i:ℂ)^2*hs

def boost (D : FieldData) (c : ℕ) (F : Matrix (Suffix D c) (Suffix D c) ℂ) : Matrix (Suffix D c) (Suffix D c) ℂ :=
  ((F * (@zeroPhase (suffixWidth D c)))*Fᴴ)*(rejectPhase D c * F)

def accept {D : FieldData} {c : ℕ} (v : Suffix D c → ℂ) (z : Suffix D c) : ℂ :=
  if z (rejectionWire D c) then 0 else v z

lemma boosted_column (D : FieldData) (c : ℕ) (F : Matrix (Suffix D c) (Suffix D c) ℂ)
    (hL : Fᴴ*F=1) (hR : F*Fᴴ=1) (i : Suffix D c) :
    let v := fun j => F j (fun _ => false)
    let g := accept v
    boost D c F i (fun _ => false) = 2*g i + (1-4*(star g ⬝ᵥ g))*v i := by
  classical
  let z : Suffix D c := fun _ => false
  let v := fun i => F i z
  let g := accept v
  let s := fun j : Suffix D c => if j (rejectionWire D c) then (-1:ℂ) else 1
  have hn : (∑ j, star (v j)*v j)=1 := by
    have hh := congrFun (congrFun hL z) z
    simpa only [v,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] using hh
  have hsign (j : Suffix D c) : s j*v j=2*g j-v j := by
    cases h : j (rejectionWire D c) <;> simp [s,g,accept,h] <;> ring
  have hinner : (∑ j, star (v j)*(s j*v j)) = 2*(star g ⬝ᵥ g)-1 := by
    rw [← hn]
    change _=2*(∑ j, star (g j)*g j) - ∑ j, star (v j)*v j
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h : j (rejectionWire D c) <;> simp [s,g,accept,h] <;> ring
  change boost D c F i z = 2*g i + (1-4*(star g ⬝ᵥ g))*v i
  unfold boost
  rw [Matrix.mul_apply]
  have piece (j : Suffix D c) :
      (F * (@zeroPhase (suffixWidth D c)) * Fᴴ) i j * (rejectPhase D c * F) j z =
      ((if i=j then (1:ℂ) else 0)*(s j*v j) - (2*v i)*(star (v j)*(s j*v j))) := by
    rw [conj_entry _ hR,Matrix.one_apply,rejectPhase,Matrix.diagonal_mul]
    change ((if i=j then (1:ℂ) else 0)-2*v i*star (v j))*(s j*v j)=_
    ring
  simp_rw [piece]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hinner]
  have hid : (∑ j, (if i=j then (1:ℂ) else 0)*(s j*v j)) = s i*v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [hid,hsign]; ring

lemma boost_prepares (D : FieldData) (hd : 2 < D.q) (c : ℕ) (b : Bool)
    (F : D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ) (hp : ProposesWeight D c b F)
    (hU : ∀ γ, (F γ)ᴴ*F γ=1 ∧ F γ*(F γ)ᴴ=1) :
    PreparesWeight D c b (fun γ => boost D c (F γ)) := by
  constructor
  · intro γ α hr hs i
    let v := fun j => F γ j (fun _ => false)
    let u := embedded (physical D c γ) (fun o => (columnWeight D γ α o:ℂ))
    have hgun : accept v = (1/2:ℂ) • u := by
      funext z; exact hp.1 γ α hr hs z
    have hu : star u ⬝ᵥ u=1 := (embedded_norm _ (phys_inj D hd c γ) _).trans (weight_norm D hd γ α hr)
    have hg : star (accept v) ⬝ᵥ accept v=(1/4:ℂ) := by
      rw [hgun,star_smul,smul_dotProduct,dotProduct_smul,hu]
      norm_num
    have hh := boosted_column D c (F γ) (hU γ).1 (hU γ).2 i
    change boost D c (F γ) i _=2*accept v i+(1-4*(star (accept v) ⬝ᵥ accept v))*v i at hh
    change boost D c (F γ) i (fun _ => false) = u i
    rw [hh,hg,hgun]
    change 2*((1/2:ℂ)*u i)+(1-4*(1/4:ℂ))*v i=u i
    ring
  · intro γ he o
    change boost D c (F γ) (physical D c γ o) (fun _ => false)=0
    rw [boosted_column D c (F γ) (hU γ).1 (hU γ).2]
    simp [accept,hp.2 γ he o]

end ExceptionalAmplification

end

set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ZeroWordCircuit (wordTape wordTape_len wordTape_pt)
namespace BoostMarker

lemma diagonal_implements {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (U : Matrix (Qubits n) (Qubits n) ℂ)
    (v : X → Qubits n) (s : X → ℂ) (ε : ℝ) (hε : 0≤ε)
    (h : ∀ x, act U (ket (v x)) = s x • ket (v x)) :
    Implements U v v (Matrix.diagonal s) ε := by
  have expansion (ψ : EuclideanSpace ℂ X) :
      embedVec v ψ = ∑ x, ψ x • ket (v x) := by
    apply WithLp.ofLp_injective; funext q; rw [Linear.ofLp_sum,Finset.sum_apply]
    simp [embedVec,Linear.ket_apply,eq_comm]
  intro ψ
  rw [expansion,act_sum,expansion]
  have he : (∑ x : X, act U (ψ x • ket (v x))) =
      ∑ x : X, (WithLp.toLp 2 ((Matrix.diagonal s).mulVec ψ.ofLp) : EuclideanSpace ℂ X) x • ket (v x) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [act_smul,h,smul_smul]
    change _ = ((Matrix.diagonal s).mulVec ψ.ofLp) x • _
    rw [Matrix.mulVec_diagonal,mul_comm]
  rw [he,sub_self,norm_zero]; positivity

def markerCircuit (D : FieldData) (c : ℕ) : List (Instr (suffixWidth D c)) :=
  let i := rejectionWire D c
  [.s i,.s i]

def markerPrinter (c : ℕ) (xs : Str) : Str :=
  let l := wordTape c xs
  let N := l.length
  let cap := l++[false,false,false,false]
  let s : RawInstr := (1,N-1,0)
  encNatCap cap N ++ encRawLayerP cap [s,s]

lemma markerPrinter_pt (c : ℕ) : PolyTimeComputable (markerPrinter c) := by
  apply Fields.polyTime_of_automatic_str
  have hl := wordTape_pt c
  have hn := Poly.comp (f := @List.length Bool) Poly.list_length hl
  have hc := list_append_comp hl (Automatic.Poly.const [false,false,false,false])
  have hs : Poly (fun x => ((1,(wordTape c x).length-1,0) : RawInstr)) := by fun_prop
  exact list_append_comp (encNatCap_poly_comp hc hn) (encRawLayerP_poly_comp hc
    (list_cons_comp hs (list_cons_comp hs (Automatic.Poly.const []))))

lemma markerPrinter_ok (D : FieldData) (c k : ℕ) :
    markerPrinter c (D.encData++encNat k) = encNat (suffixWidth D c) ++ encLayer (markerCircuit D c) := by
  let l := wordTape c (D.encData++encNat k)
  have hl : l.length = suffixWidth D c := wordTape_len _ _ _
  let cap := l++[false,false,false,false]
  have hn : suffixWidth D c+4≤cap.length := by simp [cap,hl]
  have hg : (markerCircuit D c).length ≤ cap.length := by simp [markerCircuit,cap]
  change encNatCap cap l.length ++ encRawLayerP cap _ = _
  rw [hl,encNatCap_eq cap _ (by omega)]
  change _ ++ encRawLayerP cap ((markerCircuit D c).map rawOfInstr) = _
  rw [encRawLayerP_eq cap hn _ hg]

lemma marker_uniform (c : ℕ) : UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D => (id : Suffix D c → Suffix D c)) (fun D => (id : Suffix D c → Suffix D c))
    (fun D => rejectPhase D c) := by
  refine ⟨fun D _ => suffixWidth D c,fun D _ => markerCircuit D c,markerPrinter c,2,
    markerPrinter_pt c,fun D _ k => markerPrinter_ok D c k,?_,?_⟩
  · intro D _ k
    change 2≤2*(Nat.log 2 D.q+k+2)^2
    have h : 2≤Nat.log 2 D.q+k+2 := by omega
    nlinarith
  · intro D _ k
    refine ⟨le_rfl,le_rfl,?_⟩
    unfold rejectPhase
    apply diagonal_implements _ _ _ _ (by positivity)
    intro x
    have hpad : padTo (suffixWidth D c) (id x) = x := by funext i; simp [padTo,i.isLt]
    rw [hpad]
    have hC : markerCircuit D c = [.s (rejectionWire D c)] ++ [.s (rejectionWire D c)] := rfl
    change act (circUnitary (markerCircuit D c)) (ket x) = _
    rw [hC,circUnitary_append,act_mul,act_s_ket,act_smul,act_s_ket,smul_smul]
    cases hh : x (rejectionWire D c) <;> simp

end BoostMarker

end

set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open scoped Matrix
namespace ExceptionalAmplification

lemma norm_mulVec_le_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix Y X ℂ) (hiso : Φ.conjTranspose * Φ = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have hsq : ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := by
      intro z
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
      norm_cast
      exact (Complex.normSq_eq_norm_sq z).symm
    have h_lhs : (∑ i : Y, ‖(WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))) i‖ ^ 2) =
        ∑ i : Y, (star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i).re :=
      Finset.sum_congr rfl fun i _ => hnorm _
    have h_rhs : (∑ j : X, ‖ψ j‖ ^ 2) = ∑ j : X, (star (ψ j) * ψ j).re :=
      Finset.sum_congr rfl fun j _ => hnorm _
    rw [h_lhs, h_rhs]
    have hsum : (∑ i : Y, star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i) =
        ∑ j : X, star (ψ j) * ψ j := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ x : X, ∑ y : Y, ∑ z : X, star (ψ z) * star (Φ y z) * (Φ y x * ψ x)
          = ∑ x : X, ∑ z : X, (∑ y : Y, star (Φ y z) * Φ y x) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y _
            ring
        _ = ∑ x : X, ∑ z : X, (if z = x then (1 : ℂ) else 0) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro z _
            have hm : (∑ y : Y, star (Φ y z) * Φ y x) = if z = x then 1 else 0 := by
              have h := congrFun (congrFun hiso z) x
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
            rw [hm]
        _ = ∑ x : X, star (ψ x) * ψ x := by
            apply Finset.sum_congr rfl; intro x _
            simp
    have hre := congrArg Complex.re hsum
    simpa [Complex.re_sum] using hre
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq.le

lemma block_mul {A X : Type} [Fintype A] [Fintype X] [DecidableEq A]
    (F G : A → Matrix X X ℂ) :
    subMat F * subMat G = subMat (fun a => F a * G a) := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · by_cases h : a=b
    · subst b; simp [subMat,Matrix.mul_apply]
    · simp [subMat,h]
  · intro c _ hc; simp [subMat,hc]
  · simp

lemma block_star {A X : Type} [DecidableEq A] (F : A → Matrix X X ℂ) :
    (subMat F)ᴴ = subMat (fun a => (F a)ᴴ) := by
  ext ⟨a,i⟩ ⟨b,j⟩; by_cases h : a=b
  · subst b; simp [subMat,Matrix.conjTranspose_apply]
  · simp [subMat,Matrix.conjTranspose_apply,h,Ne.symm h]

lemma block_one {A X : Type} [DecidableEq A] [DecidableEq X] :
    subMat (fun _ : A => (1 : Matrix X X ℂ)) = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a=b
  · subst b; simp [subMat,Matrix.one_apply]
  · simp [subMat,Matrix.one_apply,h]

lemma gamma_inj (D : FieldData) : Function.Injective (gammaWord D) := by
  intro a b h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < D.labW
  · exact congrFun h ⟨k,hk⟩
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : D.labW ≤ k)
    have hh := q_sq_le_two_pow_labW D
    have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
    change a.val < D.q-1 at ha; change b.val < D.q-1 at hb
    have hl : D.q-1 ≤ D.q^2 := (Nat.sub_le _ _).trans (Nat.le_self_pow (by decide) _)
    rw [Nat.testBit_lt_two_pow (by omega : a.val < 2^k),
        Nat.testBit_lt_two_pow (by omega : b.val < 2^k)]

abbrev Family (c : ℕ) := ∀ D : FieldData, D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ
abbrev ImplementsBlocks {c : ℕ} (F : Family c) :=
  UniformlyImplementsOn (fun D => 2<D.q) (fun D => ambientCode D c) (fun D => ambientCode D c)
    (fun D => subMat (F D))
abbrev UnitaryBlocks {c : ℕ} (F : Family c) := ∀ (D : FieldData) (_ : 2<D.q) (γ : D.Lab),
    (F D γ)ᴴ * F D γ=1 ∧ F D γ * (F D γ)ᴴ=1

def product {c : ℕ} (B A : Family c) : Family c := fun D γ => B D γ*A D γ
def reverse {c : ℕ} (F : Family c) : Family c := fun D γ => (F D γ)ᴴ

lemma product_unit {c : ℕ} {A B : Family c} (hA : UnitaryBlocks A) (hB : UnitaryBlocks B) :
    UnitaryBlocks (product B A) := by
  intro D hd γ
  unfold product
  obtain ⟨hAl,hAr⟩ := hA D hd γ
  obtain ⟨hBl,hBr⟩ := hB D hd γ
  rw [Matrix.conjTranspose_mul]; constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (B D γ)ᴴ,hBl,one_mul,hAl]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (A D γ),hAr,one_mul,hBr]

lemma rev_unit {c : ℕ} {F : Family c} (h : UnitaryBlocks F) : UnitaryBlocks (reverse F) := by
  intro D hd γ; simpa [reverse] using And.intro (h D hd γ).2 (h D hd γ).1

lemma full_unit {c : ℕ} {A : Family c} (h : UnitaryBlocks A) (D : FieldData) (hd : 2<D.q) :
    (subMat (A D))ᴴ*subMat (A D)=1 ∧ subMat (A D)*(subMat (A D))ᴴ=1 := by
  rw [block_star,block_mul,block_mul]; constructor
  · simpa only [(h D hd _).1] using (block_one (A := D.Lab) (X := Suffix D c))
  · simpa only [(h D hd _).2] using (block_one (A := D.Lab) (X := Suffix D c))

lemma compose {c : ℕ} {A B : Family c} (hA : ImplementsBlocks A) (hB : ImplementsBlocks B)
    (h : UnitaryBlocks A) : ImplementsBlocks (product B A) := by
  have hseq := uniformlyImplementsOn_seq hA hB (fun D hd => norm_mulVec_le_of_iso _ (full_unit h D hd).1)
  exact uniformlyImplementsOn_eq hseq fun D _ => block_mul _ _

lemma invert {c : ℕ} {F : Family c} (hF : ImplementsBlocks F) (h : UnitaryBlocks F) :
    ImplementsBlocks (reverse F) := by
  have hh := uniformlyImplementsOn_adjoint hF (by
    intro D hd; constructor
    · calc _ = _ := (full_unit h D hd).1
           _ = _ := by ext i j; simp [Matrix.one_apply]
    · calc _ = _ := (full_unit h D hd).2
           _ = _ := by ext i j; simp [Matrix.one_apply])
  exact uniformlyImplementsOn_eq hh fun D _ => block_star _

lemma frame_phase (c : ℕ) (T : ∀ D, Matrix (Suffix D c) (Suffix D c) ℂ)
    (h : UniformlyImplementsOn (fun D => 2<D.q) (fun D => (id : Suffix D c → Suffix D c))
      (fun D => (id : Suffix D c → Suffix D c)) T) : ImplementsBlocks (c := c) (fun D _ => T D) := by
  obtain ⟨fw,hp,hw⟩ := fieldWidths_poly.1
  exact uniformlyImplementsOn_frame gammaWord h (fun D _ => gamma_inj D) ⟨fw,hp,fun D _ => hw D⟩

lemma signed_diag {X : Type} [Fintype X] [DecidableEq X] (f : X → Bool) :
    let S : Matrix X X ℂ := Matrix.diagonal fun x => if f x then -1 else 1
    Sᴴ*S=1 ∧ S*Sᴴ=1 := by
  dsimp only
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  constructor <;> ext i j <;> by_cases hij : i=j
  · subst j; cases hh : f i <;> simp [hh]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  · subst j; cases hh : f i <;> simp [hh]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]

set_option maxHeartbeats 900000 in
theorem main (b : Bool) :
    ∃ (c : ℕ) (F : ∀ D : FieldData, D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ),
      UniformlyImplementsOn (fun D => 2 < D.q) (fun D => ambientCode D c)
        (fun D => ambientCode D c) (fun D => subMat (F D)) ∧
      (∀ (D : FieldData) (_ : 2 < D.q) (γ : D.Lab),
        (F D γ)ᴴ * F D γ = 1 ∧ F D γ * (F D γ)ᴴ = 1) ∧
      ∀ D : FieldData, 2 < D.q → PreparesWeight D c b (F D) := by
  obtain ⟨c,F,hF,hU,hproposal⟩ := excMagnitude_proposal b
  let Z : Family c := fun _ _ => zeroPhase
  let R : Family c := fun D _ => rejectPhase D c
  have hZ : ImplementsBlocks Z := frame_phase c _ (zeroWordPhase_uniform c)
  have hR : ImplementsBlocks R := frame_phase c _ (BoostMarker.marker_uniform c)
  have uZ : UnitaryBlocks Z := by
    intro D _ γ; simpa only [Z,zeroPhase,decide_eq_true_eq] using signed_diag (fun z : Suffix D c => decide (z=fun _ => false))
  have uR : UnitaryBlocks R := fun D _ _ => signed_diag (fun z : Suffix D c => z (rejectionWire D c))
  let U := product (product F (product Z (reverse F))) (product R F)
  have left := compose (compose (invert hF hU) hZ (rev_unit hU)) hF (product_unit (rev_unit hU) uZ)
  have right := compose hF hR hU
  have hC : ImplementsBlocks U := compose right left (product_unit hU uR)
  have hCU : UnitaryBlocks U := product_unit (product_unit hU uR) (product_unit (product_unit (rev_unit hU) uZ) hU)
  refine ⟨c,U,hC,hCU,?_⟩
  intro D hd
  have he (γ : D.Lab) : U D γ=boost D c (F D γ) := by
    simp only [U,Z,R,product,reverse,boost,Matrix.mul_assoc]
  rw [show U D=(fun γ => boost D c (F D γ)) from funext he]
  exact boost_prepares D hd c b (F D) (hproposal D hd) (hU D hd)

end ExceptionalAmplification

end

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open scoped Matrix in
theorem solution (b : Bool) :
    ∃ (c : ℕ) (F : ∀ D : FieldData, D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ),
      UniformlyImplementsOn (fun D => 2 < D.q) (fun D => ambientCode D c)
        (fun D => ambientCode D c) (fun D => subMat (F D)) ∧
      (∀ (D : FieldData) (_ : 2 < D.q) (γ : D.Lab),
        (F D γ)ᴴ * F D γ = 1 ∧ F D γ * (F D γ)ᴴ = 1) ∧
      ∀ D : FieldData, 2 < D.q → PreparesWeight D c b (F D) := ExceptionalAmplification.main b
