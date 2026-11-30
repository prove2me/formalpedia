-- Prove2me | solution 1 for GL2QFT.Circuits.cyclicProcessor_action_size
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T07:10:03.665672+00:00
-- url     : https://prove2.me/submissions/7b640c62-fb36-4089-b568-91d3748c4156

import Definitions.hex_98.hex_8d.Def_GL2QFT_Circuits_CyclicProcessor
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
/-! The reversible word compiler and its circuit proof are adapted from dmitry’s
previous accepted submissions on Prove2Me (Apache-2.0). -/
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

lemma act_t_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.t i]) (ket q) =
      (if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  rw [circUnitary_cons, circUnitary_nil, one_mul]
  change act (embedOp (mat1 gateT) (wire1 i)) (ket q) = _
  rw [act_embed1_ket]
  cases hqi : q i
  · have hupd : Function.update q i false = q := by
      funext a; by_cases hai : a = i <;> simp [hai, hqi]
    simp [gateT, hupd]
  · have hupd : Function.update q i true = q := by
      funext a; by_cases hai : a = i <;> simp [hai, hqi]
    simp [gateT, hupd]

lemma act_x_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.x i]) (ket q) = ket (Function.update q i (!q i)) := by
  rw [circUnitary_cons, circUnitary_nil, one_mul]
  change act (embedOp (mat1 pauliX) (wire1 i)) (ket q) = _
  rw [act_embed1_ket]
  cases hqi : q i <;> simp [pauliX]

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) = ket (Function.update q j (xor (q j) (q i))) := by
  let q' := Function.update q j (xor (q j) (q i))
  rw [circUnitary_cons, circUnitary_nil, one_mul]
  change act (embedOp (mat2 cnot) (wire2 i j hij)) (ket q) = ket q'
  rw [act_ket, Finset.sum_eq_single q']
  · have hout : ∀ a ∉ Set.range (wire2 i j hij), q' a = q a := by
      intro a ha
      have hw1 : (wire2 i j hij) 1 = j := rfl
      have haj : a ≠ j := fun h => ha ⟨1, by rw [hw1, h]⟩
      simp [q', haj]
    have hqi : q' i = q i := by simp [q', hij]
    have hqj : q' j = xor (q j) (q i) := by simp [q']
    have hw0 : (wire2 i j hij) 0 = i := rfl
    have hw1 : (wire2 i j hij) 1 = j := rfl
    simp only [embedOp, Matrix.of_apply]
    rw [if_pos hout]
    simp only [mat2, Matrix.submatrix_apply, Function.comp_apply, hw0, hw1, hqi, hqj, cnot,
      Matrix.of_apply, true_and, ↓reduceIte, one_smul]
  · intro y _ hy
    by_cases ha : ∀ a ∉ Set.range (wire2 i j hij), y a = q a
    · have hnot : ¬ (y i = q i ∧ y j = xor (q j) (q i)) := by
        rintro ⟨hyi, hyj⟩
        apply hy
        funext a
        by_cases hai : a = i
        · subst hai; simp [q', hij, hyi]
        · by_cases haj : a = j
          · subst haj; simp [q', hyj]
          · have : a ∉ Set.range (wire2 i j hij) := by
              rintro ⟨b, hb⟩; fin_cases b
              · exact hai hb.symm
              · exact haj hb.symm
            simp [q', haj, ha a this]
      have hw0 : (wire2 i j hij) 0 = i := rfl
      have hw1 : (wire2 i j hij) 1 = j := rfl
      simp only [embedOp, Matrix.of_apply]
      rw [if_pos ha]
      simp only [mat2, Matrix.submatrix_apply, Function.comp_apply, hw0, hw1, cnot,
        Matrix.of_apply, if_neg hnot, zero_smul]
    · simp only [embedOp, Matrix.of_apply, if_neg ha, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

def swapInstr {n : ℕ} (i j : Fin n) (hij : i ≠ j) : List (Instr n) :=
  [.cnot i j hij, .cnot j i hij.symm, .cnot i j hij]

private lemma circUnitary_cons_single {n : ℕ} (g : Instr n) (gs : List (Instr n)) :
    circUnitary (g :: gs) = circUnitary gs * circUnitary [g] := by
  rw [circUnitary_cons]
  congr 1
  rw [circUnitary_cons, circUnitary_nil, one_mul]

lemma act_swapInstr_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary (swapInstr i j hij)) (ket q) =
      ket (Function.update (Function.update q i (q j)) j (q i)) := by
  have hs : swapInstr i j hij = .cnot i j hij :: .cnot j i hij.symm :: [.cnot i j hij] := rfl
  rw [hs, circUnitary_cons_single, circUnitary_cons_single, act_mul, act_mul,
    act_cnot_ket, act_cnot_ket, act_cnot_ket]
  congr 1
  funext a
  by_cases hai : a = i
  · subst hai
    cases hqa : q a <;> cases hqj : q j <;> simp [hqa, hij, hij.symm]
  · by_cases haj : a = j
    · subst haj
      cases hqi : q i <;> cases hqa : q a <;> simp [hqi, hij, hij.symm]
    · simp [hai, haj]

lemma act_tdg_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary (tdg i)) (ket q) =
      (if q i then (-Complex.I) * Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  let s1 : List (Instr n) := [.s i]
  let t1 : List (Instr n) := [.t i]
  have h : tdg i = s1 ++ s1 ++ s1 ++ t1 := rfl
  rw [h]; simp only [circUnitary_append, act_mul, s1, t1, act_s_ket, act_t_ket, act_smul, smul_smul]
  cases q i
  · simp
  · simp only [↓reduceIte]; congr 1
    calc Complex.I * Complex.I * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4)
        = (Complex.I * Complex.I) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring
      _ = (-1) * Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by rw [Complex.I_mul_I]
      _ = -Complex.I * Complex.exp (Complex.I * ↑Real.pi / 4) := by ring

lemma omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add]
  have harg : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using congrArg ((↑) : ℝ → ℂ) hr

def q3 (a b c : Bool) : Qubits 3 | 0 => a | 1 => b | 2 => c

@[simp] lemma q3_0 (a b c : Bool) : q3 a b c 0 = a := rfl
@[simp] lemma q3_1 (a b c : Bool) : q3 a b c 1 = b := rfl
@[simp] lemma q3_2 (a b c : Bool) : q3 a b c 2 = c := rfl

lemma q3_eq_iff (q : Qubits 3) : q = q3 (q 0) (q 1) (q 2) := by
  funext i; fin_cases i <;> rfl

lemma update_q3_1 (a b c b' : Bool) : Function.update (q3 a b c) 1 b' = q3 a b' c := by
  funext i; fin_cases i <;> rfl

lemma update_q3_2 (a b c c' : Bool) : Function.update (q3 a b c) 2 c' = q3 a b c' := by
  funext i; fin_cases i <;> rfl

def ket3 (a b : Bool) (α β : ℂ) : EuclideanSpace ℂ (Qubits 3) :=
  α • ket (q3 a b false) + β • ket (q3 a b true)

lemma ket3_h2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.h 2]) (ket3 a b α β) =
      ket3 a b (((Real.sqrt 2)⁻¹ : ℂ) * (α + β)) (((Real.sqrt 2)⁻¹ : ℂ) * (α - β)) := by
  simp only [ket3, act_add, act_smul, act_h_ket, q3_2, update_q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul]
  ext y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma ket3_cnot12 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 1 2 (by decide)]) (ket3 a b α β) =
      if b then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_1, q3_2, update_q3_2]
  cases b <;> simp [add_comm]

lemma ket3_cnot02 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 0 2 (by decide)]) (ket3 a b α β) =
      if a then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_0, q3_2, update_q3_2]
  cases a <;> simp [add_comm]

lemma ket3_t2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.t 2]) (ket3 a b α β) =
      ket3 a b α (Complex.exp (Complex.I * Real.pi / 4) * β) := by
  simp only [ket3, act_add, act_smul, act_t_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

lemma ket3_tdg2 (a b : Bool) (α β : ℂ) :
    act (circUnitary (tdg 2)) (ket3 a b α β) =
      ket3 a b α ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * β) := by
  simp only [ket3, act_add, act_smul, act_tdg_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

lemma act_ccx3Mid_ket (a b c : Bool) :
    act (circUnitary ccx3Mid) (ket (q3 a b c)) =
      (if a && b then -Complex.I else 1) • ket (q3 a b (xor c (a && b))) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := sqrt2_inv_sq
  have hωω' : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = z := by
    intro z
    calc Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'ω : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z) = z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω2 : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z) = Complex.I * z := by
    intro z
    calc Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z)
        = (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) * z := by ring
      _ = Complex.I * z := by rw [omega_sq]
  have hω'2 : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = -Complex.I * z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = ((Complex.I * Complex.I) * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = ((-1) * Complex.I) * z := by rw [Complex.I_mul_I, omega_sq]
      _ = -Complex.I * z := by ring
  let gh2 : List (Instr 3) := [.h 2]
  let gc12 : List (Instr 3) := [.cnot 1 2 (by decide)]
  let gc02 : List (Instr 3) := [.cnot 0 2 (by decide)]
  let gt2 : List (Instr 3) := [.t 2]
  have hsplit : ccx3Mid =
      gh2 ++ gc12 ++ tdg 2 ++ gc02 ++
      gt2 ++ gc12 ++ tdg 2 ++ gc02 ++
      gt2 ++ gh2 := by
    simp [ccx3Mid, gh2, gc12, gc02, gt2, List.append_assoc]
  set α₀ : ℂ := if c then 0 else 1
  set β₀ : ℂ := if c then 1 else 0
  have hket : ket (q3 a b c) = ket3 a b α₀ β₀ := by cases c <;> simp [ket3, α₀, β₀]
  rw [hsplit, hket]; simp only [circUnitary_append, act_mul]
  change act (circUnitary [.h 2]) (act (circUnitary [.t 2]) (act (circUnitary [.cnot 0 2 (by decide)])
    (act (circUnitary (tdg 2)) (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.t 2])
      (act (circUnitary [.cnot 0 2 (by decide)]) (act (circUnitary (tdg 2))
        (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.h 2])
          (ket3 a b α₀ β₀)))))))))) = _
  rw [ket3_h2, ket3_cnot12]
  have h12 : ∀ u v : ℂ, s * (s * (u + v) + s * (u - v)) = u ∧ s * (s * (u + v) - s * (u - v)) = v := by
    intro u v; constructor
    · calc s * (s * (u + v) + s * (u - v)) = (s * s) * (2 * u) := by ring
        _ = (2 : ℂ)⁻¹ * (2 * u) := by rw [hs2]
        _ = u := by ring
    · calc s * (s * (u + v) - s * (u - v)) = (s * s) * (2 * v) := by ring
        _ = (2 : ℂ)⁻¹ * (2 * v) := by rw [hs2]
        _ = v := by ring
  cases b
  · rw [if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      change ket3 false false _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, hω'ω, ket3_cnot02, if_pos rfl, ket3_t2, hωω', ket3_h2]
      change ket3 true false _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
  · rw [if_pos rfl, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_cnot12, if_pos rfl,
        ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      change ket3 false true _ _ = _
      rw [(h12 α₀ β₀).1, (h12 α₀ β₀).2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_pos rfl,
        ket3_tdg2, hω'2, ket3_cnot02, if_pos rfl, ket3_t2, hω2, ket3_h2]
      have hfin1 : s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))) = -Complex.I * β₀ := by
        calc _ = -Complex.I * ((s * s) * (2 * β₀)) := by ring
          _ = -Complex.I * ((2 : ℂ)⁻¹ * (2 * β₀)) := by rw [hs2]
          _ = -Complex.I * β₀ := by ring
      have hfin2 : s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀))) = -Complex.I * α₀ := by
        calc _ = -Complex.I * ((s * s) * (2 * α₀)) := by ring
          _ = -Complex.I * ((2 : ℂ)⁻¹ * (2 * α₀)) := by rw [hs2]
          _ = -Complex.I * α₀ := by ring
      change ket3 true true _ _ = _
      rw [hfin1, hfin2]
      cases c <;> simp [α₀, β₀, ket3]

lemma act_ccx3_ket (q : Qubits 3) :
    act (circUnitary ccx3) (ket q) =
      ket (Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  have hq : q = q3 (q 0) (q 1) (q 2) := q3_eq_iff q
  rw [hq]
  set a := q 0; set b := q 1; set c := q 2
  let gt1 : List (Instr 3) := [.t 1]
  let gc01 : List (Instr 3) := [.cnot 0 1 (by decide)]
  let gt0 : List (Instr 3) := [.t 0]
  have hsplit : ccx3 =
      ccx3Mid ++ gt1 ++ gc01 ++ gt0 ++ tdg 1 ++ gc01 := by
    simp [ccx3, gt1, gc01, gt0, List.append_assoc]
  rw [hsplit]
  simp only [circUnitary_append, act_mul, act_ccx3Mid_ket, act_smul, act_t_ket, act_cnot_ket,
    act_tdg_ket, update_q3_1, q3_0, q3_1, q3_2, gt1, gc01, gt0]
  have hup : Function.update (q3 a b c) 2 (xor c (a && b)) = q3 a b (xor c (a && b)) :=
    update_q3_2 a b c _
  rw [hup]
  cases a <;> cases b <;> simp [q3, update_q3_1]
  · rw [smul_smul, ← neg_smul, show -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4))) = 1 by
      calc -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4)))
          = -(Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) := by ring
        _ = -(Complex.I * Complex.I) := by rw [omega_sq]
        _ = 1 := by simp [Complex.I_mul_I], one_smul]
  · rw [smul_smul, ← neg_smul, show -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4))) = 1 by
      calc -(Complex.exp (Complex.I * Real.pi / 4) * (Complex.I * Complex.exp (Complex.I * Real.pi / 4)))
          = -(Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) := by ring
        _ = -(Complex.I * Complex.I) := by rw [omega_sq]
        _ = 1 := by simp [Complex.I_mul_I], one_smul]
  · rw [smul_smul, smul_smul, ← neg_smul, show -(Complex.I * Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) = 1 by
      rw [mul_assoc, omega_sq]; simp [Complex.I_mul_I], one_smul]


/-! ### Part 2b: `RGate`, `BState`, `evalRaw`, `compileRaw`, and Circuit Equivalence -/

lemma act_ccx_wire3_ket {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (q : Qubits n) :
    act (circUnitary (mapCirc (wire3 i j k hij hik hjk) ccx3)) (ket q) =
      ket (Function.update q k (xor (q k) (q i && q j))) := by
  let e := wire3 i j k hij hik hjk
  let q' := Function.update q k (xor (q k) (q i && q j))
  rw [circUnitary_mapCirc, act_ket, Finset.sum_eq_single q']
  · have hout : ∀ a ∉ Set.range e, q' a = q a := by
      intro a ha
      have hw2 : e 2 = k := rfl
      have hak : a ≠ k := fun h => ha ⟨2, by rw [hw2, h]⟩
      simp [q', hak]
    have hcomp : ∀ u : Fin 3, q' (e u) = Function.update (q ∘ e) 2 (xor ((q ∘ e) 2) ((q ∘ e) 0 && (q ∘ e) 1)) u := by
      intro u
      have hw0 : e 0 = i := rfl
      have hw1 : e 1 = j := rfl
      have hw2 : e 2 = k := rfl
      fin_cases u
      · simp [q', hw0, hik]
      · simp [q', hw1, hjk]
      · simp [q', hw0, hw1, hw2]
    have hqe : q' ∘ e = Function.update (q ∘ e) 2 (xor ((q ∘ e) 2) ((q ∘ e) 0 && (q ∘ e) 1)) :=
      funext hcomp
    have hmat : (circUnitary ccx3) (q' ∘ e) (q ∘ e) = 1 := by
      have hx := congrArg (fun v : EuclideanSpace ℂ (Qubits 3) => v.ofLp (q' ∘ e)) (act_ccx3_ket (q ∘ e))
      rw [act_ket, euclid_sum_ofLp, ← hqe] at hx
      rw [Finset.sum_eq_single (q' ∘ e)] at hx
      · simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one] at hx
        exact hx
      · intro b _ hb
        simp [ket_apply, if_neg hb.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [embedOp, Matrix.of_apply]
    rw [if_pos hout, hmat, one_smul]
  · intro y _ hy
    by_cases ha : ∀ a ∉ Set.range e, y a = q a
    · have hne : y ∘ e ≠ Function.update (q ∘ e) 2 (xor ((q ∘ e) 2) ((q ∘ e) 0 && (q ∘ e) 1)) := by
        intro h
        apply hy
        funext a
        by_cases hai : a = i
        · have := congrFun h 0
          have hw0 : e 0 = i := rfl
          rw [hai]
          simpa [Function.comp_apply, hw0, q', hik] using this
        · by_cases haj : a = j
          · have := congrFun h 1
            have hw1 : e 1 = j := rfl
            rw [haj]
            simpa [Function.comp_apply, hw1, q', hjk] using this
          · by_cases hak : a = k
            · have := congrFun h 2
              have hw0 : e 0 = i := rfl
              have hw1 : e 1 = j := rfl
              have hw2 : e 2 = k := rfl
              rw [hak]
              simpa [Function.comp_apply, hw0, hw1, hw2, q'] using this
            · have hae : a ∉ Set.range e := by
                rintro ⟨u, hu⟩; fin_cases u
                · exact hai hu.symm
                · exact haj hu.symm
                · exact hak hu.symm
              simp [q', hak, ha a hae]
      have hmat0 : (circUnitary ccx3) (y ∘ e) (q ∘ e) = 0 := by
        have hx := congrArg (fun v : EuclideanSpace ℂ (Qubits 3) => v.ofLp (y ∘ e)) (act_ccx3_ket (q ∘ e))
        rw [act_ket, euclid_sum_ofLp] at hx
        rw [Finset.sum_eq_single (y ∘ e)] at hx
        · simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, if_neg hne, ↓reduceIte, mul_one] at hx
          exact hx
        · intro b _ hb
          simp [ket_apply, if_neg hb.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp only [embedOp, Matrix.of_apply]
      rw [if_pos ha, hmat0, zero_smul]
    · simp only [embedOp, Matrix.of_apply]
      rw [if_neg ha, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

def RGate.eval (g : RGate) (σ : ℕ → Bool) : ℕ → Bool :=
  if g.1 = 0 then Function.update σ g.2.1 (!σ g.2.1)
  else if g.1 = 1 then Function.update σ g.2.2.1 (xor (σ g.2.2.1) (σ g.2.1))
  else if g.1 = 2 then Function.update σ g.2.2.2 (xor (σ g.2.2.2) (σ g.2.1 && σ g.2.2.1))
  else σ

def evalRaw (gs : List RGate) (σ : ℕ → Bool) : ℕ → Bool :=
  gs.foldl (fun s g => g.eval s) σ

def RGate.Valid (n s₀ : ℕ) (g : RGate) : Prop :=
  (g.1 = 0 ∧ s₀ ≤ g.2.1 ∧ g.2.1 < n) ∨
  (g.1 = 1 ∧ g.2.1 < n ∧ s₀ ≤ g.2.2.1 ∧ g.2.2.1 < n ∧ g.2.1 ≠ g.2.2.1) ∨
  (g.1 = 2 ∧ g.2.1 < n ∧ g.2.2.1 < n ∧ s₀ ≤ g.2.2.2 ∧ g.2.2.2 < n ∧
    g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2)

lemma RGate.Valid_mono {n n' s₀ s₀' : ℕ} {g : RGate} (hg : g.Valid n s₀)
    (hn : n ≤ n') (hs : s₀' ≤ s₀) : g.Valid n' s₀' := by
  rcases hg with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl ⟨h0, hs.trans h1, lt_of_lt_of_le h2 hn⟩
  · exact Or.inr (Or.inl ⟨h0, lt_of_lt_of_le h1 hn, hs.trans h2, lt_of_lt_of_le h3 hn, h4⟩)
  · exact Or.inr (Or.inr ⟨h0, lt_of_lt_of_le h1 hn, lt_of_lt_of_le h2 hn,
      hs.trans h3, lt_of_lt_of_le h4 hn, h5, h6, h7⟩)

lemma RGate.eval_involutive {n : ℕ} {g : RGate} (hg : g.Valid n 0) (σ : ℕ → Bool) :
    g.eval (g.eval σ) = σ := by
  rcases hg with ⟨h0, _, _⟩ | ⟨h0, _, _, _, hne⟩ | ⟨h0, _, _, _, _, _, h13, h23⟩
  · funext a; simp only [RGate.eval, if_pos h0]
    by_cases ha : a = g.2.1
    · subst ha; simp
    · simp [ha]
  · funext a; simp only [RGate.eval, show g.1 ≠ 0 by omega, ↓reduceIte, if_pos h0]
    by_cases ha : a = g.2.2.1
    · subst ha; simp [hne]
    · simp [ha]
  · funext a; simp only [RGate.eval, show g.1 ≠ 0 by omega, show g.1 ≠ 1 by omega, ↓reduceIte,
      if_pos h0]
    by_cases ha : a = g.2.2.2
    · subst ha; simp [h13, h23]
    · simp [ha]

lemma RGate.eval_lt {n s₀ : ℕ} {g : RGate} (hg : g.Valid n s₀) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < s₀) : g.eval σ i = σ i := by
  rcases hg with ⟨h0, hlo, _⟩ | ⟨h0, _, hlo, _, _⟩ | ⟨h0, _, _, hlo, _, _, _, _⟩
  · simp [RGate.eval, h0, show i ≠ g.2.1 by omega]
  · simp [RGate.eval, show g.1 ≠ 0 by omega, h0, show i ≠ g.2.2.1 by omega]
  · simp [RGate.eval, show g.1 ≠ 0 by omega, show g.1 ≠ 1 by omega, h0, show i ≠ g.2.2.2 by omega]

lemma RGate.eval_ge {n s₀ : ℕ} {g : RGate} (hg : g.Valid n s₀) (σ : ℕ → Bool)
    {i : ℕ} (hi : n ≤ i) : g.eval σ i = σ i := by
  rcases hg with ⟨h0, _, hhi⟩ | ⟨h0, _, _, hhi, _⟩ | ⟨h0, _, _, _, hhi, _, _, _⟩
  · simp [RGate.eval, h0, show i ≠ g.2.1 by omega]
  · simp [RGate.eval, show g.1 ≠ 0 by omega, h0, show i ≠ g.2.2.1 by omega]
  · simp [RGate.eval, show g.1 ≠ 0 by omega, show g.1 ≠ 1 by omega, h0, show i ≠ g.2.2.2 by omega]

lemma RGate.eval_congr_lt {n s₀ : ℕ} {g : RGate} (hg : g.Valid n s₀) (σ₁ σ₂ : ℕ → Bool)
    (h : ∀ i, i < n → σ₁ i = σ₂ i) :
    ∀ i, i < n → g.eval σ₁ i = g.eval σ₂ i := by
  intro i hi
  rcases hg with ⟨h0, _, h1⟩ | ⟨h0, h1, _, h2, _⟩ | ⟨h0, h1, h2, _, h3, _, _, _⟩
  · simp only [RGate.eval, if_pos h0]
    by_cases hai : i = g.2.1
    · rw [hai]; simp [h g.2.1 h1]
    · simp [hai, h i hi]
  · simp only [RGate.eval, show g.1 ≠ 0 by omega, ↓reduceIte, if_pos h0]
    by_cases hai : i = g.2.2.1
    · rw [hai]; simp [h _ h1, h _ h2]
    · simp [hai, h i hi]
  · simp only [RGate.eval, show g.1 ≠ 0 by omega, show g.1 ≠ 1 by omega, ↓reduceIte, if_pos h0]
    by_cases hai : i = g.2.2.2
    · rw [hai]; simp [h _ h1, h _ h2, h _ h3]
    · simp [hai, h i hi]

lemma evalRaw_nil (σ : ℕ → Bool) : evalRaw [] σ = σ := rfl
lemma evalRaw_cons (g : RGate) (gs : List RGate) (σ : ℕ → Bool) :
    evalRaw (g :: gs) σ = evalRaw gs (g.eval σ) := rfl
lemma evalRaw_append (gs₁ gs₂ : List RGate) (σ : ℕ → Bool) :
    evalRaw (gs₁ ++ gs₂) σ = evalRaw gs₂ (evalRaw gs₁ σ) := by
  simp [evalRaw, List.foldl_append]

lemma evalRaw_reverse {n : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n 0) (σ : ℕ → Bool) :
    evalRaw gs.reverse (evalRaw gs σ) = σ := by
  induction gs generalizing σ with
  | nil => rfl
  | cons g gs ih =>
      rw [List.reverse_cons, evalRaw_cons, evalRaw_append,
        ih (fun x hx => h x (List.mem_cons_of_mem g hx)), evalRaw_cons, evalRaw_nil,
        RGate.eval_involutive (h g List.mem_cons_self)]

lemma evalRaw_lt {n s₀ : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n s₀) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < s₀) : evalRaw gs σ i = σ i := by
  induction gs generalizing σ with
  | nil => rfl
  | cons g gs ih =>
      rw [evalRaw_cons, ih (fun x hx => h x (List.mem_cons_of_mem g hx)),
        RGate.eval_lt (h g List.mem_cons_self) σ hi]

lemma evalRaw_ge {n s₀ : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n s₀) (σ : ℕ → Bool)
    {i : ℕ} (hi : n ≤ i) : evalRaw gs σ i = σ i := by
  induction gs generalizing σ with
  | nil => rfl
  | cons g gs ih =>
      rw [evalRaw_cons, ih (fun x hx => h x (List.mem_cons_of_mem g hx)),
        RGate.eval_ge (h g List.mem_cons_self) σ hi]

lemma evalRaw_congr_lt {n : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n 0)
    (σ₁ σ₂ : ℕ → Bool) (hσ : ∀ i, i < n → σ₁ i = σ₂ i) :
    ∀ i, i < n → evalRaw gs σ₁ i = evalRaw gs σ₂ i := by
  induction gs generalizing σ₁ σ₂ with
  | nil => exact hσ
  | cons g gs ih =>
      rw [evalRaw_cons, evalRaw_cons]
      exact ih (fun x hx => h x (List.mem_cons_of_mem g hx)) _ _
        (RGate.eval_congr_lt (h g List.mem_cons_self) σ₁ σ₂ hσ)

lemma compileRaw_append (n : ℕ) (gs₁ gs₂ : List RGate) :
    compileRaw n (gs₁ ++ gs₂) = compileRaw n gs₁ ++ compileRaw n gs₂ := by
  simp [compileRaw, List.flatMap_append]

lemma toInstr_length_le (n : ℕ) (g : RGate) : (RGate.toInstr n g).length ≤ ccx3.length := by
  unfold RGate.toInstr
  split_ifs <;> simp [ccx3, ccx3Mid, tdg, mapCirc]

lemma compileRaw_length_le (n : ℕ) (gs : List RGate) :
    (compileRaw n gs).length ≤ ccx3.length * gs.length := by
  induction gs with
  | nil => simp [compileRaw]
  | cons g gs ih =>
      simp only [compileRaw, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      have h1 := toInstr_length_le n g
      rw [Nat.mul_succ]
      omega

def extendQ {n : ℕ} (q : Qubits n) (a : ℕ) : Bool :=
  if h : a < n then q ⟨a, h⟩ else false

def restrictQ (n : ℕ) (σ : ℕ → Bool) : Qubits n :=
  fun i => σ i.val

lemma restrictQ_update {n : ℕ} (q : Qubits n) (k : Fin n) (b : Bool) :
    restrictQ n (Function.update (extendQ q) k.val b) = Function.update q k b := by
  funext i
  by_cases hik : i = k
  · subst hik; simp [restrictQ]
  · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
    simp [restrictQ, extendQ, i.isLt, hne, hik]

lemma act_toInstr_ket {n : ℕ} (g : RGate) (hg : g.Valid n 0) (q : Qubits n) :
    act (circUnitary (RGate.toInstr n g)) (ket q) = ket (restrictQ n (g.eval (extendQ q))) := by
  rcases hg with ⟨h0, _, hi⟩ | ⟨h0, h1, _, h2, hne⟩ | ⟨h0, h1, h2, _, h3, h12, h13, h23⟩
  · simp only [RGate.toInstr, dif_pos h0, dif_pos hi, act_x_ket, RGate.eval, if_pos h0]
    congr 1; symm
    have heq : extendQ q g.2.1 = q ⟨g.2.1, hi⟩ := by simp [extendQ, hi]
    rw [heq]
    exact restrictQ_update q ⟨g.2.1, hi⟩ (!q ⟨g.2.1, hi⟩)
  · have hne0 : g.1 ≠ 0 := by omega
    have hij : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.1 ≠ g.2.2.1 := ⟨h1, h2, hne⟩
    simp only [RGate.toInstr, dif_neg hne0, dif_pos h0, dif_pos hij, act_cnot_ket,
      RGate.eval, if_neg hne0, if_pos h0]
    congr 1; symm
    have heq1 : extendQ q g.2.1 = q ⟨g.2.1, h1⟩ := by simp [extendQ, h1]
    have heq2 : extendQ q g.2.2.1 = q ⟨g.2.2.1, h2⟩ := by simp [extendQ, h2]
    rw [heq1, heq2]
    exact restrictQ_update q ⟨g.2.2.1, h2⟩ (xor (q ⟨g.2.2.1, h2⟩) (q ⟨g.2.1, h1⟩))
  · have hne0 : g.1 ≠ 0 := by omega
    have hne1 : g.1 ≠ 1 := by omega
    have hijk : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.2.2 < n ∧
        g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2 := ⟨h1, h2, h3, h12, h13, h23⟩
    simp only [RGate.toInstr, dif_neg hne0, dif_neg hne1, dif_pos h0, dif_pos hijk,
      act_ccx_wire3_ket, RGate.eval, if_neg hne0, if_neg hne1, if_pos h0]
    congr 1; symm
    have heq1 : extendQ q g.2.1 = q ⟨g.2.1, h1⟩ := by simp [extendQ, h1]
    have heq2 : extendQ q g.2.2.1 = q ⟨g.2.2.1, h2⟩ := by simp [extendQ, h2]
    have heq3 : extendQ q g.2.2.2 = q ⟨g.2.2.2, h3⟩ := by simp [extendQ, h3]
    rw [heq1, heq2, heq3]
    exact restrictQ_update q ⟨g.2.2.2, h3⟩ (xor (q ⟨g.2.2.2, h3⟩) (q ⟨g.2.1, h1⟩ && q ⟨g.2.2.1, h2⟩))

lemma act_compileRaw_ket {n : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n 0) (q : Qubits n) :
    act (circUnitary (compileRaw n gs)) (ket q) = ket (restrictQ n (evalRaw gs (extendQ q))) := by
  induction gs generalizing q with
  | nil =>
      have hact1 : act (circUnitary ([] : List (Instr n))) (ket q) = ket q := by
        rw [circUnitary_nil]; apply WithLp.ofLp_injective; funext y; simp [act]
      simp only [compileRaw, List.flatMap_nil, evalRaw_nil]
      rw [hact1]
      congr 1
      funext i; simp [restrictQ, extendQ, i.isLt]
  | cons g gs ih =>
      have hcomp : compileRaw n (g :: gs) = RGate.toInstr n g ++ compileRaw n gs := rfl
      rw [hcomp, circUnitary_append, act_mul, act_toInstr_ket g (h g List.mem_cons_self) q,
        ih (fun x hx => h x (List.mem_cons_of_mem g hx))]
      congr 1
      funext i
      simp only [restrictQ, evalRaw_cons]
      exact evalRaw_congr_lt gs (fun x hx => h x (List.mem_cons_of_mem g hx))
        (extendQ (restrictQ n (g.eval (extendQ q)))) (g.eval (extendQ q))
        (fun a ha => by simp [extendQ, ha, restrictQ]) i.val i.isLt

lemma circUnitary_compileRaw {n : ℕ} (gs : List RGate) (h : ∀ g ∈ gs, g.Valid n 0) :
    circUnitary (compileRaw n gs) = permMat (fun q : Qubits n => restrictQ n (evalRaw gs (extendQ q))) := by
  apply matrix_eq_of_act_ket
  intro q
  rw [act_compileRaw_ket gs h q, act_permMat]

/-! ### Part 3a: `bitsVal`, `BInv`, and Reversible Logic/Arithmetic Primitives -/

def bitsVal (σ : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | w :: ws => (if σ w then 1 else 0) + 2 * bitsVal σ ws

lemma bitsVal_nil (σ : ℕ → Bool) : bitsVal σ [] = 0 := rfl

lemma bitsVal_cons (σ : ℕ → Bool) (w : ℕ) (ws : List ℕ) :
    bitsVal σ (w :: ws) = (if σ w then 1 else 0) + 2 * bitsVal σ ws := rfl

lemma bitsVal_lt (σ : ℕ → Bool) (ws : List ℕ) : bitsVal σ ws < 2 ^ ws.length := by
  induction ws with
  | nil => simp [bitsVal]
  | cons w ws ih =>
      simp only [bitsVal, List.length_cons, pow_succ']
      cases σ w <;> simp <;> omega

lemma bitsVal_congr {σ₁ σ₂ : ℕ → Bool} {ws : List ℕ} (h : ∀ w ∈ ws, σ₁ w = σ₂ w) :
    bitsVal σ₁ ws = bitsVal σ₂ ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [bitsVal]
      rw [h w List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem w hx))]

lemma bitsVal_append (σ : ℕ → Bool) (xs ys : List ℕ) :
    bitsVal σ (xs ++ ys) = bitsVal σ xs + 2 ^ xs.length * bitsVal σ ys := by
  induction xs with
  | nil => simp [bitsVal]
  | cons x xs ih =>
      simp only [List.cons_append, bitsVal, List.length_cons, pow_succ', ih]
      ring

lemma bitsVal_take (σ : ℕ → Bool) (k : ℕ) (ws : List ℕ) :
    bitsVal σ (ws.take k) = bitsVal σ ws % 2 ^ k := by
  induction k generalizing ws with
  | zero => simp [bitsVal, Nat.mod_one]
  | succ k ih =>
      cases ws with
      | nil => simp [bitsVal]
      | cons w ws =>
          simp only [List.take_succ_cons, bitsVal_cons, ih, pow_succ']
          have hdiv := Nat.div_add_mod (bitsVal σ ws) (2 ^ k)
          have hrem : bitsVal σ ws % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
          have hb : (if σ w then 1 else 0) < 2 := by cases σ w <;> simp
          have hsum : (if σ w then 1 else 0) + 2 * (2 ^ k * (bitsVal σ ws / 2 ^ k) + bitsVal σ ws % 2 ^ k) =
              ((if σ w then 1 else 0) + 2 * (bitsVal σ ws % 2 ^ k)) + (bitsVal σ ws / 2 ^ k) * (2 * 2 ^ k) := by ring
          conv_rhs => rw [← hdiv, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

lemma bitsVal_drop (σ : ℕ → Bool) (k : ℕ) (ws : List ℕ) :
    bitsVal σ (ws.drop k) = bitsVal σ ws / 2 ^ k := by
  induction k generalizing ws with
  | zero => simp [bitsVal]
  | succ k ih =>
      cases ws with
      | nil => simp [bitsVal]
      | cons w ws =>
          simp only [List.drop_succ_cons, bitsVal_cons, ih, pow_succ', ← Nat.div_div_eq_div_mul]
          cases σ w <;> simp
          · rw [show (1 + 2 * bitsVal σ ws) / 2 = bitsVal σ ws by omega]

def boolsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * boolsVal bs

lemma boolsVal_lt (bs : List Bool) : boolsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [boolsVal]
  | cons b bs ih =>
      simp only [boolsVal, List.length_cons, pow_succ']
      cases b <;> simp <;> omega

lemma natToBools_length (cap : List Bool) (n : ℕ) :
    (natToBools cap n).length = cap.length := by
  unfold natToBools
  suffices h : ∀ (l : List Bool) (m : ℕ) (acc : List Bool),
      ((l.foldl (fun (st : ℕ × List Bool) (_ : Bool) => (st.1 / 2, (st.1 % 2 = 1) :: st.2)) (m, acc)).2).length =
        acc.length + l.length by
    simpa using h cap n []
  intro l
  induction l with
  | nil => intro m acc; simp
  | cons _ l ih =>
      intro m acc
      simp only [List.foldl_cons, List.length_cons, ih]
      omega

lemma boolsVal_natToBools (cap : List Bool) (n : ℕ) :
    boolsVal (natToBools cap n) = n % 2 ^ cap.length := by
  unfold natToBools
  suffices h : ∀ (l : List Bool) (m : ℕ) (acc : List Bool),
      boolsVal ((l.foldl (fun (st : ℕ × List Bool) (_ : Bool) =>
        (st.1 / 2, (st.1 % 2 = 1) :: st.2)) (m, acc)).2.reverse) =
        boolsVal acc.reverse + 2 ^ acc.length * (m % 2 ^ l.length) by
    simpa [boolsVal] using h cap n []
  intro l
  induction l with
  | nil => intro m acc; simp [boolsVal, Nat.mod_one]
  | cons _ l ih =>
      intro m acc
      simp only [List.foldl_cons, ih, List.reverse_cons, List.length_cons]
      have happ : ∀ xs ys : List Bool, boolsVal (xs ++ ys) = boolsVal xs + 2 ^ xs.length * boolsVal ys := by
        intro xs ys; induction xs with
        | nil => simp [boolsVal]
        | cons x xs ihx => simp only [List.cons_append, boolsVal, List.length_cons, pow_succ', ihx]; ring
      rw [happ, List.length_reverse]
      have hb : boolsVal [decide (m % 2 = 1)] = m % 2 := by
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, boolsVal]
      rw [hb]
      have hm2 : m = m % 2 + 2 * (m / 2) := by omega
      have hm2d : m / 2 = 2 ^ l.length * (m / 2 / 2 ^ l.length) + (m / 2 % 2 ^ l.length) :=
        (Nat.div_add_mod (m / 2) (2 ^ l.length)).symm
      have hmrem : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hlrem : m / 2 % 2 ^ l.length < 2 ^ l.length := Nat.mod_lt _ (by positivity)
      have hmod : m % 2 ^ (l.length + 1) = m % 2 + 2 * (m / 2 % 2 ^ l.length) := by
        have hstep : m = (m % 2 + 2 * (m / 2 % 2 ^ l.length)) + (m / 2 / 2 ^ l.length) * 2 ^ (l.length + 1) := by
          rw [pow_succ']
          conv_lhs => rw [hm2, hm2d]
          ring
        conv_lhs => rw [hstep]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
      rw [hmod, pow_succ']
      ring

def BInv (st₀ st₁ : BState) (Q : (ℕ → Bool) → (ℕ → Bool) → Prop) : Prop :=
  st₀.1 ≤ st₁.1 ∧
  ∃ δ : List RGate, st₁.2 = δ.reverse ++ st₀.2 ∧
    (∀ g ∈ δ, g.Valid st₁.1 st₀.1) ∧
    ∀ σ : ℕ → Bool, (∀ i, st₀.1 ≤ i → σ i = false) →
      (∀ i, i < st₀.1 → evalRaw δ σ i = σ i) ∧
      (∀ i, st₁.1 ≤ i → evalRaw δ σ i = false) ∧
      Q σ (evalRaw δ σ)

lemma BInv_refl (st : BState) : BInv st st (fun _ _ => True) := by
  refine ⟨le_rfl, [], by simp, by simp, fun σ hzero => ⟨fun _ _ => rfl, hzero, trivial⟩⟩

lemma BInv_refl_eq (st : BState) : BInv st st (fun σ σ' => σ' = σ) := by
  refine ⟨le_rfl, [], by simp, by simp, fun σ hzero => ⟨fun _ _ => rfl, hzero, rfl⟩⟩

lemma BInv_weaken {st₀ st₁ : BState} {Q₁ Q₂ : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (h : BInv st₀ st₁ Q₁) (himp : ∀ σ σ', Q₁ σ σ' → Q₂ σ σ') :
    BInv st₀ st₁ Q₂ := by
  rcases h with ⟨hle, δ, heq, hval, hsem⟩
  refine ⟨hle, δ, heq, hval, fun σ hz => ?_⟩
  rcases hsem σ hz with ⟨hlt, hge, hq⟩
  exact ⟨hlt, hge, himp σ (evalRaw δ σ) hq⟩

lemma BInv_trans {st₀ st₁ st₂ : BState} {Q₁ Q₂ : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (h₁ : BInv st₀ st₁ Q₁) (h₂ : BInv st₁ st₂ Q₂) :
    BInv st₀ st₂ (fun σ σ₂ => ∃ σ₁,
      (∀ i, i < st₀.1 → σ₁ i = σ i) ∧
      (∀ i, st₁.1 ≤ i → σ₁ i = false) ∧
      (∀ i, i < st₁.1 → σ₂ i = σ₁ i) ∧
      Q₁ σ σ₁ ∧ Q₂ σ₁ σ₂) := by
  rcases h₁ with ⟨hle1, δ₁, heq1, hval1, hsem1⟩
  rcases h₂ with ⟨hle2, δ₂, heq2, hval2, hsem2⟩
  refine ⟨hle1.trans hle2, δ₁ ++ δ₂, ?_, ?_, fun σ hz => ?_⟩
  · rw [heq2, heq1, List.reverse_append, List.append_assoc]
  · intro g hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · exact RGate.Valid_mono (hval1 g hg1) hle2 le_rfl
    · exact RGate.Valid_mono (hval2 g hg2) le_rfl hle1
  · rcases hsem1 σ hz with ⟨hlt1, hge1, hq1⟩
    rcases hsem2 (evalRaw δ₁ σ) hge1 with ⟨hlt2, hge2, hq2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [evalRaw_append, hlt2 i (lt_of_lt_of_le hi hle1), hlt1 i hi]
    · intro i hi
      rw [evalRaw_append]; exact hge2 i hi
    · rw [evalRaw_append]
      exact ⟨evalRaw δ₁ σ, hlt1, hge1, hlt2, hq1, hq2⟩

lemma constBit_spec (b : Bool) (st : BState) :
    (constBit b st).1 < (constBit b st).2.1 ∧
    BInv st (constBit b st).2 (fun _ σ' => σ' (constBit b st).1 = b) := by
  dsimp only [constBit]
  refine ⟨Nat.lt_succ_self _, Nat.le_succ _, if b then [rgX st.1] else [], ?_, ?_, fun σ hz => ?_⟩
  · cases b <;> simp
  · cases b <;> simp [rgX, RGate.Valid]
  · cases b
    · refine ⟨fun _ _ => rfl, fun i hi => hz i (by omega), ?_⟩
      simp [evalRaw, hz st.1 le_rfl]
    · refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · simp [evalRaw, RGate.eval, rgX, show i ≠ st.1 by omega]
      · simp [evalRaw, RGate.eval, rgX, show i ≠ st.1 by omega, hz i (by omega)]
      · simp [evalRaw, RGate.eval, rgX, hz st.1 le_rfl]

lemma notBit_spec {a : ℕ} {st : BState} (ha : a < st.1) :
    (notBit a st).1 < (notBit a st).2.1 ∧
    BInv st (notBit a st).2 (fun σ σ' => σ' (notBit a st).1 = !σ a) := by
  dsimp only [notBit]
  refine ⟨Nat.lt_succ_self _, Nat.le_succ _, [rgCnot a st.1, rgX st.1],
    by simp, ?_, fun σ hz => ?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inr (Or.inl ⟨rfl, Nat.lt_succ_of_lt ha, le_rfl, Nat.lt_succ_self _, ha.ne⟩)
    · rcases List.mem_singleton.mp hg with rfl
      exact Or.inl ⟨rfl, le_rfl, Nat.lt_succ_self _⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · simp [evalRaw, RGate.eval, rgCnot, rgX, show i ≠ st.1 by omega]
    · simp [evalRaw, RGate.eval, rgCnot, rgX, show i ≠ st.1 by omega, hz i (by omega)]
    · simp [evalRaw, RGate.eval, rgCnot, rgX, hz st.1 le_rfl]

lemma xorBit_spec {a b : ℕ} {st : BState} (ha : a < st.1) (hb : b < st.1) :
    (xorBit a b st).1 < (xorBit a b st).2.1 ∧
    BInv st (xorBit a b st).2 (fun σ σ' => σ' (xorBit a b st).1 = xor (σ a) (σ b)) := by
  dsimp only [xorBit]
  refine ⟨Nat.lt_succ_self _, Nat.le_succ _, [rgCnot a st.1, rgCnot b st.1],
    by simp, ?_, fun σ hz => ?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inr (Or.inl ⟨rfl, Nat.lt_succ_of_lt ha, le_rfl, Nat.lt_succ_self _, ha.ne⟩)
    · rcases List.mem_singleton.mp hg with rfl
      exact Or.inr (Or.inl ⟨rfl, Nat.lt_succ_of_lt hb, le_rfl, Nat.lt_succ_self _, hb.ne⟩)
  · refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · simp [evalRaw, RGate.eval, rgCnot, show i ≠ st.1 by omega]
    · simp [evalRaw, RGate.eval, rgCnot, show i ≠ st.1 by omega, hz i (by omega)]
    · simp [evalRaw, RGate.eval, rgCnot, hb.ne, hz st.1 le_rfl, Bool.xor_comm]

lemma andBit_spec {a b : ℕ} {st : BState} (ha : a < st.1) (hb : b < st.1) :
    (andBit a b st).1 < (andBit a b st).2.1 ∧
    BInv st (andBit a b st).2 (fun σ σ' => σ' (andBit a b st).1 = (σ a && σ b)) := by
  by_cases hab : a = b
  · subst hab
    have heq : andBit a a st = (st.1, (st.1 + 1, rgCnot a st.1 :: st.2)) := by simp [andBit]
    rw [heq]
    refine ⟨Nat.lt_succ_self _, Nat.le_succ _, [rgCnot a st.1], by simp, ?_, fun σ hz => ?_⟩
    · intro g hg
      rcases List.mem_singleton.mp hg with rfl
      exact Or.inr (Or.inl ⟨rfl, Nat.lt_succ_of_lt ha, le_rfl, Nat.lt_succ_self _, ha.ne⟩)
    · refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · simp [evalRaw, RGate.eval, rgCnot, show i ≠ st.1 by omega]
      · dsimp at hi; simp [evalRaw, RGate.eval, rgCnot, show i ≠ st.1 by omega, hz i (by omega)]
      · simp [evalRaw, RGate.eval, rgCnot, hz st.1 le_rfl]
  · have heq : andBit a b st = (st.1, (st.1 + 1, rgCcx a b st.1 :: st.2)) := by simp [andBit, hab]
    rw [heq]
    refine ⟨Nat.lt_succ_self _, Nat.le_succ _, [rgCcx a b st.1], by simp, ?_, fun σ hz => ?_⟩
    · intro g hg
      rcases List.mem_singleton.mp hg with rfl
      exact Or.inr (Or.inr ⟨rfl, Nat.lt_succ_of_lt ha, Nat.lt_succ_of_lt hb, le_rfl,
        Nat.lt_succ_self _, hab, ha.ne, hb.ne⟩)
    · refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · simp [evalRaw, RGate.eval, rgCcx, show i ≠ st.1 by omega]
      · dsimp at hi; simp [evalRaw, RGate.eval, rgCcx, show i ≠ st.1 by omega, hz i (by omega)]
      · simp [evalRaw, RGate.eval, rgCcx, hz st.1 le_rfl]

lemma muxBit_spec {sel a b : ℕ} {st : BState} (hs : sel < st.1) (ha : a < st.1) (hb : b < st.1) :
    (muxBit sel a b st).1 < (muxBit sel a b st).2.1 ∧
    BInv st (muxBit sel a b st).2 (fun σ σ' => σ' (muxBit sel a b st).1 = if σ sel then σ a else σ b) := by
  dsimp only [muxBit]
  obtain ⟨hd, hinv1⟩ := xorBit_spec (st := st) ha hb
  obtain ⟨hsd, hinv2⟩ := andBit_spec (st := (xorBit a b st).2) (lt_of_lt_of_le hs hinv1.1) hd
  obtain ⟨hw, hinv3⟩ := xorBit_spec (st := (andBit sel (xorBit a b st).1 (xorBit a b st).2).2)
    (lt_of_lt_of_le hb (hinv1.1.trans hinv2.1)) hsd
  refine ⟨hw, BInv_weaken (BInv_trans (BInv_trans hinv1 hinv2) hinv3) ?_⟩
  rintro σ σ₃ ⟨σ₂, hlt₁₂, _, h23, ⟨σ₁, hlt₀₁, _, h12, hq1, hq2⟩, hq3⟩
  have hsel1 : σ₁ sel = σ sel := hlt₀₁ sel hs
  have hb1 : σ₁ b = σ b := hlt₀₁ b hb
  have hb2 : σ₂ b = σ₁ b := h12 b (lt_of_lt_of_le hb hinv1.1)
  rw [hq3, hq2, hq1, hb2, hsel1, hb1]
  cases σ sel <;> cases σ a <;> cases σ b <;> rfl

lemma fullAdder_spec {a b cin : ℕ} {st : BState}
    (ha : a < st.1) (hb : b < st.1) (hc : cin < st.1) :
    (fullAdder a b cin st).1.1 < (fullAdder a b cin st).2.1 ∧
    (fullAdder a b cin st).1.2 < (fullAdder a b cin st).2.1 ∧
    BInv st (fullAdder a b cin st).2 (fun σ σ' =>
      (if σ' (fullAdder a b cin st).1.1 then 1 else 0) +
      2 * (if σ' (fullAdder a b cin st).1.2 then 1 else 0) =
        (if σ a then 1 else 0) + (if σ b then 1 else 0) + (if σ cin then 1 else 0)) := by
  let p1 := xorBit a b st
  obtain ⟨haxb, hi1⟩ := xorBit_spec (st := st) ha hb
  let p2 := xorBit p1.1 cin p1.2
  obtain ⟨hs, hi2⟩ := xorBit_spec (st := p1.2) haxb (lt_of_lt_of_le hc hi1.1)
  let p3 := andBit a b p2.2
  obtain ⟨hc1, hi3⟩ := andBit_spec (st := p2.2)
    (lt_of_lt_of_le ha (hi1.1.trans hi2.1)) (lt_of_lt_of_le hb (hi1.1.trans hi2.1))
  let p4 := andBit p1.1 cin p3.2
  obtain ⟨hc2, hi4⟩ := andBit_spec (st := p3.2)
    (lt_of_lt_of_le haxb (hi2.1.trans hi3.1)) (lt_of_lt_of_le hc (hi1.1.trans (hi2.1.trans hi3.1)))
  let p5 := xorBit p3.1 p4.1 p4.2
  obtain ⟨hcout, hi5⟩ := xorBit_spec (st := p4.2) (lt_of_lt_of_le hc1 hi4.1) hc2
  refine ⟨lt_of_lt_of_le hs (hi3.1.trans (hi4.1.trans hi5.1)), hcout, ?_⟩
  refine BInv_weaken (BInv_trans (BInv_trans (BInv_trans (BInv_trans hi1 hi2) hi3) hi4) hi5) ?_
  rintro σ σ₅ ⟨σ₄, _, _, h45, ⟨σ₃, _, _, h34, ⟨σ₂, _, _, h23, ⟨σ₁, h01, _, h12, hq1, hq2⟩, hq3⟩, hq4⟩, hq5⟩
  have hs_eq : σ₅ p2.1 = σ₂ p2.1 := by
    rw [h45 _ (lt_of_lt_of_le hs (hi3.1.trans hi4.1)), h34 _ (lt_of_lt_of_le hs hi3.1), h23 _ hs]
  have hc1_eq : σ₄ p3.1 = σ₃ p3.1 := h34 _ hc1
  have ha2 : σ₂ a = σ a := by rw [h12 a (lt_of_lt_of_le ha hi1.1), h01 a ha]
  have hb2 : σ₂ b = σ b := by rw [h12 b (lt_of_lt_of_le hb hi1.1), h01 b hb]
  have ha3 : σ₃ a = σ a := by rw [h23 a (lt_of_lt_of_le ha (hi1.1.trans hi2.1)), ha2]
  have hb3 : σ₃ b = σ b := by rw [h23 b (lt_of_lt_of_le hb (hi1.1.trans hi2.1)), hb2]
  have haxb1 : σ₁ p1.1 = xor (σ a) (σ b) := hq1
  have haxb2 : σ₂ p1.1 = xor (σ a) (σ b) := by rw [h12 _ haxb, haxb1]
  have haxb3 : σ₃ p1.1 = xor (σ a) (σ b) := by rw [h23 _ (lt_of_lt_of_le haxb hi2.1), haxb2]
  have hc1' : σ₁ cin = σ cin := h01 cin hc
  have hc2' : σ₂ cin = σ cin := by rw [h12 cin (lt_of_lt_of_le hc hi1.1), hc1']
  have hc3' : σ₃ cin = σ cin := by rw [h23 cin (lt_of_lt_of_le hc (hi1.1.trans hi2.1)), hc2']
  have hb_sum : σ₅ (fullAdder a b cin st).1.1 = xor (xor (σ a) (σ b)) (σ cin) := by
    dsimp only [fullAdder]
    rw [hs_eq, hq2, haxb1, hc1']
  have hb_cout : σ₅ (fullAdder a b cin st).1.2 =
      xor (σ a && σ b) (xor (σ a) (σ b) && σ cin) := by
    dsimp only [fullAdder]
    rw [hq5, hc1_eq, hq4, hq3, ha2, hb2, haxb3, hc3']
  have hite : ∀ x y : Bool, x = y → (if x = true then (1 : ℕ) else 0) = if y = true then 1 else 0 := by
    rintro _ _ rfl; rfl
  rw [hite _ _ hb_sum, hite _ _ hb_cout]
  cases σ a <;> cases σ b <;> cases σ cin <;> decide

/-! ### Part 3b: Multi-bit Combinators (`constBits`, `notBits`, `addBitsAux`, `subLtBits`, `muxBits`) -/

lemma foldl_constBitsStep_shift (bs acc : List ℕ) (l : List Bool) (st : BState) :
    let r0 := l.foldl constBitsStep ([], st)
    let rp := l.foldl constBitsStep (acc, st)
    rp.1 = r0.1 ++ acc ∧ rp.2 = r0.2 := by
  induction l generalizing acc st with
  | nil => simp
  | cons b l ih =>
      simp only [List.foldl_cons, constBitsStep]
      have h1 := ih [((constBit b st).1)] (constBit b st).2
      have h2 := ih ((constBit b st).1 :: acc) (constBit b st).2
      refine ⟨?_, ?_⟩
      · rw [h2.1, h1.1, List.append_assoc]; rfl
      · rw [h2.2, h1.2]

lemma constBits_cons (b : Bool) (bs : List Bool) (st : BState) :
    constBits (b :: bs) st =
      let p := constBit b st
      let r := constBits bs p.2
      (p.1 :: r.1, r.2) := by
  simp only [constBits, List.foldl_cons, constBitsStep]
  have h := foldl_constBitsStep_shift [] [(constBit b st).1] bs (constBit b st).2
  dsimp only at h
  rw [h.1, h.2, List.reverse_append, List.reverse_singleton, List.singleton_append]

lemma constBits_spec (bs : List Bool) (st : BState) :
    (constBits bs st).1.length = bs.length ∧
    (∀ w ∈ (constBits bs st).1, w < (constBits bs st).2.1) ∧
    BInv st (constBits bs st).2 (fun _ σ' => bitsVal σ' (constBits bs st).1 = boolsVal bs) := by
  induction bs generalizing st with
  | nil =>
      refine ⟨rfl, by simp [constBits], BInv_weaken (BInv_refl st) fun _ _ _ => rfl⟩
  | cons b bs ih =>
      rw [constBits_cons]
      obtain ⟨hw, hi1⟩ := constBit_spec b st
      obtain ⟨hlen, hmem, hi2⟩ := ih (constBit b st).2
      refine ⟨by simp [hlen], ?_, BInv_weaken (BInv_trans hi1 hi2) ?_⟩
      · intro w hwm
        rcases List.mem_cons.mp hwm with rfl | hwm
        · exact lt_of_lt_of_le hw hi2.1
        · exact hmem w hwm
      · rintro σ σ₂ ⟨σ₁, _, _, h12, hq1, hq2⟩
        simp only [bitsVal, boolsVal]
        rw [h12 _ hw, hq1, hq2]

lemma foldl_notBitsStep_shift (acc : List ℕ) (l : List ℕ) (st : BState) :
    let r0 := l.foldl notBitsStep ([], st)
    let rp := l.foldl notBitsStep (acc, st)
    rp.1 = r0.1 ++ acc ∧ rp.2 = r0.2 := by
  induction l generalizing acc st with
  | nil => simp
  | cons x l ih =>
      simp only [List.foldl_cons, notBitsStep]
      have h1 := ih [((notBit x st).1)] (notBit x st).2
      have h2 := ih ((notBit x st).1 :: acc) (notBit x st).2
      refine ⟨?_, ?_⟩
      · rw [h2.1, h1.1, List.append_assoc]; rfl
      · rw [h2.2, h1.2]

lemma notBits_cons (x : ℕ) (xs : List ℕ) (st : BState) :
    notBits (x :: xs) st =
      let p := notBit x st
      let r := notBits xs p.2
      (p.1 :: r.1, r.2) := by
  simp only [notBits, List.foldl_cons, notBitsStep]
  have h := foldl_notBitsStep_shift [(notBit x st).1] xs (notBit x st).2
  dsimp only at h
  rw [h.1, h.2, List.reverse_append, List.reverse_singleton, List.singleton_append]

lemma notBits_spec (xs : List ℕ) (st : BState) (hxs : ∀ x ∈ xs, x < st.1) :
    (notBits xs st).1.length = xs.length ∧
    (∀ w ∈ (notBits xs st).1, w < (notBits xs st).2.1) ∧
    BInv st (notBits xs st).2 (fun σ σ' =>
      bitsVal σ' (notBits xs st).1 = 2 ^ xs.length - 1 - bitsVal σ xs) := by
  induction xs generalizing st with
  | nil =>
      refine ⟨rfl, by simp [notBits], BInv_weaken (BInv_refl st) fun _ _ _ => by simp [notBits, bitsVal]⟩
  | cons x xs ih =>
      rw [notBits_cons]
      have hx : x < st.1 := hxs x List.mem_cons_self
      obtain ⟨hw, hi1⟩ := notBit_spec (st := st) hx
      obtain ⟨hlen, hmem, hi2⟩ := ih (notBit x st).2
        (fun y hy => lt_of_lt_of_le (hxs y (List.mem_cons_of_mem x hy)) hi1.1)
      refine ⟨by simp [hlen], ?_, BInv_weaken (BInv_trans hi1 hi2) ?_⟩
      · intro w hwm
        rcases List.mem_cons.mp hwm with rfl | hwm
        · exact lt_of_lt_of_le hw hi2.1
        · exact hmem w hwm
      · rintro σ σ₂ ⟨σ₁, h01, _, h12, hq1, hq2⟩
        have hxs_eq : bitsVal σ₁ xs = bitsVal σ xs :=
          bitsVal_congr fun y hy => h01 y (hxs y (List.mem_cons_of_mem x hy))
        rw [bitsVal_cons, h12 _ hw, hq1, hq2, hxs_eq, bitsVal_cons]
        have hlt := bitsVal_lt σ xs
        simp only [List.length_cons, pow_succ']
        cases σ x <;> simp <;> omega

lemma foldl_addBitsStep_shift (pref : List ℕ) (xs ys : List ℕ) (cin : ℕ) (st : BState) :
    let r0 := xs.foldl addBitsStep (([], ys, cin), st)
    let rp := xs.foldl addBitsStep ((pref, ys, cin), st)
    rp.1.1 = r0.1.1 ++ pref ∧ rp.1.2 = r0.1.2 ∧ rp.2 = r0.2 := by
  induction xs generalizing pref ys cin st with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, addBitsStep]
      set p := fullAdder x (ys.head?.getD 0) cin st
      have h1 := ih [p.1.1] (ys.drop 1) p.1.2 p.2
      have h2 := ih (p.1.1 :: pref) (ys.drop 1) p.1.2 p.2
      refine ⟨?_, ?_, ?_⟩
      · rw [h2.1, h1.1, List.append_assoc]; rfl
      · rw [h2.2.1, h1.2.1]
      · rw [h2.2.2, h1.2.2]

lemma addBitsAux_cons (x : ℕ) (xs : List ℕ) (y : ℕ) (ys : List ℕ) (cin : ℕ) (st : BState) :
    addBitsAux (x :: xs) (y :: ys) cin st =
      let p := fullAdder x y cin st
      let r := addBitsAux xs ys p.1.2 p.2
      ((p.1.1 :: r.1.1, r.1.2), r.2) := by
  simp only [addBitsAux, List.foldl_cons, addBitsStep]
  change (let r1 := xs.foldl addBitsStep (([(fullAdder x y cin st).1.1], ys, (fullAdder x y cin st).1.2),
      (fullAdder x y cin st).2); ((r1.1.1.reverse, r1.1.2.2), r1.2)) = _
  have h := foldl_addBitsStep_shift [(fullAdder x y cin st).1.1] xs ys
    (fullAdder x y cin st).1.2 (fullAdder x y cin st).2
  dsimp only at h
  dsimp only
  rw [h.1, h.2.2]
  have hcout : (xs.foldl addBitsStep (([(fullAdder x y cin st).1.1], ys, (fullAdder x y cin st).1.2),
      (fullAdder x y cin st).2)).1.2.2 =
      (xs.foldl addBitsStep (([], ys, (fullAdder x y cin st).1.2),
      (fullAdder x y cin st).2)).1.2.2 := congrArg Prod.snd h.2.1
  rw [hcout, List.reverse_append, List.reverse_singleton, List.singleton_append]

lemma addBitsAux_spec (xs ys : List ℕ) (cin : ℕ) (st : BState)
    (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < st.1) (hys : ∀ y ∈ ys, y < st.1) (hc : cin < st.1) :
    (addBitsAux xs ys cin st).1.1.length = xs.length ∧
    (∀ w ∈ (addBitsAux xs ys cin st).1.1, w < (addBitsAux xs ys cin st).2.1) ∧
    (addBitsAux xs ys cin st).1.2 < (addBitsAux xs ys cin st).2.1 ∧
    BInv st (addBitsAux xs ys cin st).2 (fun σ σ' =>
      bitsVal σ' (addBitsAux xs ys cin st).1.1 +
      2 ^ xs.length * (if σ' (addBitsAux xs ys cin st).1.2 then 1 else 0) =
        bitsVal σ xs + bitsVal σ ys + (if σ cin then 1 else 0)) := by
  induction xs generalizing ys cin st with
  | nil =>
      cases ys with
      | nil =>
          refine ⟨rfl, by simp [addBitsAux], hc, le_rfl, [], by simp [addBitsAux], by simp,
            fun σ hz => ⟨fun _ _ => rfl, hz, by simp [addBitsAux, bitsVal, evalRaw]; rfl⟩⟩
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [addBitsAux_cons]
          have hx : x < st.1 := hxs x List.mem_cons_self
          have hy : y < st.1 := hys y List.mem_cons_self
          obtain ⟨hs0, hc0, hi1⟩ := fullAdder_spec (st := st) hx hy hc
          obtain ⟨hl, hmem, hcout, hi2⟩ := ih ys (fullAdder x y cin st).1.2 (fullAdder x y cin st).2 hlen
            (fun a ha => lt_of_lt_of_le (hxs a (List.mem_cons_of_mem x ha)) hi1.1)
            (fun b hb => lt_of_lt_of_le (hys b (List.mem_cons_of_mem y hb)) hi1.1) hc0
          refine ⟨by simp [hl], ?_, hcout, BInv_weaken (BInv_trans hi1 hi2) ?_⟩
          · intro w hwm
            rcases List.mem_cons.mp hwm with rfl | hwm
            · exact lt_of_lt_of_le hs0 hi2.1
            · exact hmem w hwm
          · rintro σ σ₂ ⟨σ₁, h01, _, h12, hq1, hq2⟩
            have hxs1 : bitsVal σ₁ xs = bitsVal σ xs :=
              bitsVal_congr fun a ha => h01 a (hxs a (List.mem_cons_of_mem x ha))
            have hys1 : bitsVal σ₁ ys = bitsVal σ ys :=
              bitsVal_congr fun b hb => h01 b (hys b (List.mem_cons_of_mem y hb))
            rw [bitsVal_cons, h12 _ hs0]
            simp only [List.length_cons, pow_succ']
            rw [bitsVal_cons, bitsVal_cons]
            linarith [hq1, hq2, hxs1, hys1]

lemma subLtBits_spec (xs ys : List ℕ) (st : BState)
    (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x < st.1) (hys : ∀ y ∈ ys, y < st.1) :
    (subLtBits xs ys st).1.1.length = xs.length ∧
    (∀ w ∈ (subLtBits xs ys st).1.1, w < (subLtBits xs ys st).2.1) ∧
    (subLtBits xs ys st).1.2 < (subLtBits xs ys st).2.1 ∧
    BInv st (subLtBits xs ys st).2 (fun σ σ' =>
      σ' (subLtBits xs ys st).1.2 = decide (bitsVal σ xs < bitsVal σ ys) ∧
      (bitsVal σ ys ≤ bitsVal σ xs →
        bitsVal σ' (subLtBits xs ys st).1.1 = bitsVal σ xs - bitsVal σ ys)) := by
  dsimp only [subLtBits]
  set p1 := notBits ys st
  obtain ⟨hnlen, hnmem, hi1⟩ := notBits_spec ys st hys
  set p2 := constBit true p1.2
  obtain ⟨hone, hi2⟩ := constBit_spec true p1.2
  set p3 := addBitsAux xs p1.1 p2.1 p2.2
  obtain ⟨hal, hamem, hacout, hi3⟩ := addBitsAux_spec xs p1.1 p2.1 p2.2 (hlen.trans hnlen.symm)
    (fun x hx => lt_of_lt_of_le (hxs x hx) (hi1.1.trans hi2.1))
    (fun w hw => lt_of_lt_of_le (hnmem w hw) hi2.1) hone
  set p4 := notBit p3.1.2 p3.2
  obtain ⟨hlt, hi4⟩ := notBit_spec (st := p3.2) hacout
  refine ⟨hal, fun w hw => lt_of_lt_of_le (hamem w hw) hi4.1, hlt, ?_⟩
  refine BInv_weaken (BInv_trans (BInv_trans (BInv_trans hi1 hi2) hi3) hi4) ?_
  rintro σ σ₄ ⟨σ₃, _, _, h34, ⟨σ₂, _, _, h23, ⟨σ₁, h01, _, h12, hq1, hq2⟩, hq3⟩, hq4⟩
  have hxs1 : bitsVal σ₁ xs = bitsVal σ xs :=
    bitsVal_congr fun x hx => h01 x (hxs x hx)
  have hxs2 : bitsVal σ₂ xs = bitsVal σ xs := by
    rw [← hxs1]; exact bitsVal_congr fun x hx => h12 x (lt_of_lt_of_le (hxs x hx) hi1.1)
  have hnys2 : bitsVal σ₂ p1.1 = bitsVal σ₁ p1.1 :=
    bitsVal_congr fun w hw => h12 w (hnmem w hw)
  have hdiff4 : bitsVal σ₄ p3.1.1 = bitsVal σ₃ p3.1.1 :=
    bitsVal_congr fun w hw => h34 w (hamem w hw)
  have hys_lt : bitsVal σ ys < 2 ^ xs.length := by rw [hlen]; exact bitsVal_lt σ ys
  have hdiff_lt : bitsVal σ₃ p3.1.1 < 2 ^ xs.length := by
    rw [← hal]; exact bitsVal_lt σ₃ p3.1.1
  have hsum_eq :
      bitsVal σ₃ p3.1.1 + 2 ^ xs.length * (if σ₃ p3.1.2 then 1 else 0) =
        2 ^ xs.length + bitsVal σ xs - bitsVal σ ys := by
    rw [hq3, hxs2, hnys2, hq1, hq2, ← hlen]
    simp only [if_true]
    have hpow : 1 ≤ 2 ^ xs.length := Nat.one_le_two_pow
    have hys_sub : bitsVal σ ys ≤ 2 ^ xs.length + bitsVal σ xs := by omega
    have hys_sub1 : bitsVal σ ys ≤ 2 ^ xs.length - 1 := by omega
    zify [hpow, hys_lt.le, hys_sub, hys_sub1]
    ring
  rw [hq4, hdiff4]
  constructor
  · by_cases hlt_nat : bitsVal σ xs < bitsVal σ ys
    · have hc3 : σ₃ (addBitsAux xs p1.1 p2.1 p2.2).1.2 = false := by
        cases h : σ₃ (addBitsAux xs p1.1 p2.1 p2.2).1.2
        · rfl
        · have h' : σ₃ p3.1.2 = true := h
          rw [h'] at hsum_eq; simp at hsum_eq; omega
      simp [hc3, hlt_nat]
    · have hc3 : σ₃ (addBitsAux xs p1.1 p2.1 p2.2).1.2 = true := by
        cases h : σ₃ (addBitsAux xs p1.1 p2.1 p2.2).1.2
        · have h' : σ₃ p3.1.2 = false := h
          rw [h'] at hsum_eq; simp at hsum_eq; omega
        · rfl
      simp [hc3, hlt_nat]
  · intro hle
    have hc3 : σ₃ p3.1.2 = true := by
      cases h : σ₃ p3.1.2
      · rw [h] at hsum_eq; simp at hsum_eq; omega
      · rfl
    simp only [hc3, ↓reduceIte, mul_one] at hsum_eq
    omega

lemma foldl_muxBitsStep_shift (sel : ℕ) (pref xs ys : List ℕ) (st : BState) :
    let r0 := xs.foldl (muxBitsStep sel) (([], ys), st)
    let rp := xs.foldl (muxBitsStep sel) ((pref, ys), st)
    rp.1.1 = r0.1.1 ++ pref ∧ rp.1.2 = r0.1.2 ∧ rp.2 = r0.2 := by
  induction xs generalizing pref ys st with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, muxBitsStep]
      set p := muxBit sel x (ys.head?.getD 0) st
      have h1 := ih [p.1] (ys.drop 1) p.2
      have h2 := ih (p.1 :: pref) (ys.drop 1) p.2
      refine ⟨?_, ?_, ?_⟩
      · rw [h2.1, h1.1, List.append_assoc]; rfl
      · rw [h2.2.1, h1.2.1]
      · rw [h2.2.2, h1.2.2]

lemma muxBits_cons (sel x : ℕ) (xs : List ℕ) (y : ℕ) (ys : List ℕ) (st : BState) :
    muxBits sel (x :: xs) (y :: ys) st =
      let p := muxBit sel x y st
      let r := muxBits sel xs ys p.2
      (p.1 :: r.1, r.2) := by
  simp only [muxBits, List.foldl_cons, muxBitsStep, List.head?_cons, Option.getD_some,
    List.drop_one, List.tail_cons]
  have h := foldl_muxBitsStep_shift sel [(muxBit sel x y st).1] xs ys (muxBit sel x y st).2
  dsimp only at h
  rw [h.1, h.2.2, List.reverse_append, List.reverse_singleton, List.singleton_append]

lemma muxBits_spec (sel : ℕ) (xs ys : List ℕ) (st : BState)
    (hlen : xs.length = ys.length) (hs : sel < st.1)
    (hxs : ∀ x ∈ xs, x < st.1) (hys : ∀ y ∈ ys, y < st.1) :
    (muxBits sel xs ys st).1.length = xs.length ∧
    (∀ w ∈ (muxBits sel xs ys st).1, w < (muxBits sel xs ys st).2.1) ∧
    BInv st (muxBits sel xs ys st).2 (fun σ σ' =>
      bitsVal σ' (muxBits sel xs ys st).1 = if σ sel then bitsVal σ xs else bitsVal σ ys) := by
  induction xs generalizing ys st with
  | nil =>
      cases ys with
      | nil =>
          refine ⟨rfl, by simp [muxBits], BInv_weaken (BInv_refl st) fun σ _ _ => by simp [muxBits, bitsVal]⟩
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [muxBits_cons]
          have hx : x < st.1 := hxs x List.mem_cons_self
          have hy : y < st.1 := hys y List.mem_cons_self
          obtain ⟨hw, hi1⟩ := muxBit_spec hs hx hy
          obtain ⟨hl, hmem, hi2⟩ := ih ys (muxBit sel x y st).2 hlen (lt_of_lt_of_le hs hi1.1)
            (fun a ha => lt_of_lt_of_le (hxs a (List.mem_cons_of_mem x ha)) hi1.1)
            (fun b hb => lt_of_lt_of_le (hys b (List.mem_cons_of_mem y hb)) hi1.1)
          refine ⟨by simp [hl], ?_, BInv_weaken (BInv_trans hi1 hi2) ?_⟩
          · intro w hwm
            rcases List.mem_cons.mp hwm with rfl | hwm
            · exact lt_of_lt_of_le hw hi2.1
            · exact hmem w hwm
          · rintro σ σ₂ ⟨σ₁, h01, _, h12, hq1, hq2⟩
            have hxs1 : bitsVal σ₁ xs = bitsVal σ xs :=
              bitsVal_congr fun a ha => h01 a (hxs a (List.mem_cons_of_mem x ha))
            have hys1 : bitsVal σ₁ ys = bitsVal σ ys :=
              bitsVal_congr fun b hb => h01 b (hys b (List.mem_cons_of_mem y hb))
            have hsel1 : σ₁ sel = σ sel := h01 sel hs
            rw [bitsVal_cons, h12 _ hw, hq1, hq2, hxs1, hys1, hsel1, bitsVal_cons, bitsVal_cons]
            cases σ sel <;> simp

/-! ### Part 3c: Arithmetic Circuits (`mulBits`, `divModConstBits`, `roundDivConstBits`, `phaseDivBits`, `shiftModConstBits`) & Reversible Combinators -/

lemma bitsVal_append' (σ : ℕ → Bool) (xs ys : List ℕ) :
    bitsVal σ (xs ++ ys) = bitsVal σ xs + 2 ^ xs.length * bitsVal σ ys := by
  induction xs with
  | nil => simp [bitsVal]
  | cons x xs ih =>
      simp only [List.cons_append, bitsVal_cons, List.length_cons, pow_succ', ih]
      ring

lemma bitsVal_replicate_false (σ : ℕ → Bool) (z : ℕ) (hz : σ z = false) (k : ℕ) :
    bitsVal σ (List.replicate k z) = 0 := by
  induction k with
  | zero => simp [bitsVal]
  | succ k ih => simp [List.replicate_succ, bitsVal_cons, hz, ih]

lemma bitsVal_rev_append_singleton (σ : ℕ → Bool) (xs : List ℕ) (x : ℕ) :
    bitsVal σ (xs ++ [x]).reverse = (if σ x then 1 else 0) + 2 * bitsVal σ xs.reverse := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, bitsVal_cons]

lemma bitsVal_take' (σ : ℕ → Bool) (xs : List ℕ) (k : ℕ) :
    bitsVal σ (xs.take k) = bitsVal σ xs % 2 ^ k := by
  by_cases hk : xs.length ≤ k
  · rw [List.take_of_length_le hk]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (bitsVal_lt σ xs)
      (Nat.pow_le_pow_right (by norm_num) hk))).symm
  · have hlt : k ≤ xs.length := Nat.le_of_not_ge hk
    have heq := congrArg (bitsVal σ) (List.take_append_drop k xs)
    rw [bitsVal_append', List.length_take_of_le hlt] at heq
    rw [← heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    simpa [List.length_take_of_le hlt] using bitsVal_lt σ (xs.take k)

lemma bitsVal_take_eq_of_lt (σ : ℕ → Bool) (xs : List ℕ) (k : ℕ)
    (hlt : bitsVal σ xs < 2 ^ k) : bitsVal σ (xs.take k) = bitsVal σ xs := by
  rw [bitsVal_take', Nat.mod_eq_of_lt hlt]

lemma boolsVal_append (xs ys : List Bool) :
    boolsVal (xs ++ ys) = boolsVal xs + 2 ^ xs.length * boolsVal ys := by
  induction xs with
  | nil => simp [boolsVal]
  | cons x xs ih =>
      simp only [List.cons_append, boolsVal, List.length_cons, pow_succ', ih]
      ring

lemma boolsVal_replicate_false (k : ℕ) : boolsVal (List.replicate k false) = 0 := by
  induction k with
  | zero => simp [boolsVal]
  | succ k ih => simp [List.replicate_succ, boolsVal, ih]

lemma bitsVal_take_cons_eq {σ : ℕ → Bool} {z : ℕ} {xs : List ℕ} {k : ℕ}
    (hz : σ z = false) (_ : 1 ≤ k) :
    bitsVal σ (z :: xs.take (k - 1)) = 2 * bitsVal σ (xs.take (k - 1)) := by
  rw [bitsVal_cons, hz]; simp

lemma BState_bound_constBit (b : Bool) (st : BState) :
    (constBit b st).2.1 = st.1 + 1 ∧ (constBit b st).2.2.length ≤ st.2.length + 1 := by
  cases b <;> simp [constBit]

lemma BState_bound_notBit (a : ℕ) (st : BState) :
    (notBit a st).2.1 = st.1 + 1 ∧ (notBit a st).2.2.length = st.2.length + 2 := by
  simp [notBit]

lemma BState_bound_xorBit (a b : ℕ) (st : BState) :
    (xorBit a b st).2.1 = st.1 + 1 ∧ (xorBit a b st).2.2.length = st.2.length + 2 := by
  simp [xorBit]

lemma BState_bound_andBit (a b : ℕ) (st : BState) :
    (andBit a b st).2.1 = st.1 + 1 ∧ (andBit a b st).2.2.length = st.2.length + 1 := by
  simp only [andBit]; split_ifs <;> exact ⟨rfl, rfl⟩

lemma BState_bound_muxBit (sel a b : ℕ) (st : BState) :
    (muxBit sel a b st).2.1 = st.1 + 3 ∧ (muxBit sel a b st).2.2.length = st.2.length + 5 := by
  dsimp only [muxBit]
  have h1 := BState_bound_xorBit a b st
  have h2 := BState_bound_andBit sel (xorBit a b st).1 (xorBit a b st).2
  have h3 := BState_bound_xorBit b (andBit sel (xorBit a b st).1 (xorBit a b st).2).1
    (andBit sel (xorBit a b st).1 (xorBit a b st).2).2
  omega

lemma BState_bound_fullAdder (a b cin : ℕ) (st : BState) :
    (fullAdder a b cin st).2.1 = st.1 + 5 ∧ (fullAdder a b cin st).2.2.length = st.2.length + 8 := by
  dsimp only [fullAdder]
  have h1 := BState_bound_xorBit a b st
  have h2 := BState_bound_xorBit (xorBit a b st).1 cin (xorBit a b st).2
  have h3 := BState_bound_andBit a b (xorBit (xorBit a b st).1 cin (xorBit a b st).2).2
  have h4 := BState_bound_andBit (xorBit a b st).1 cin
    (andBit a b (xorBit (xorBit a b st).1 cin (xorBit a b st).2).2).2
  have h5 := BState_bound_xorBit
    (andBit a b (xorBit (xorBit a b st).1 cin (xorBit a b st).2).2).1
    (andBit (xorBit a b st).1 cin (andBit a b (xorBit (xorBit a b st).1 cin (xorBit a b st).2).2).2).1
    (andBit (xorBit a b st).1 cin (andBit a b (xorBit (xorBit a b st).1 cin (xorBit a b st).2).2).2).2
  omega

lemma BState_bound_constBits (bs : List Bool) (st : BState) :
    (constBits bs st).2.1 = st.1 + bs.length ∧ (constBits bs st).2.2.length ≤ st.2.length + bs.length := by
  induction bs generalizing st with
  | nil => simp [constBits]
  | cons b bs ih =>
      rw [constBits_cons]; dsimp only
      have h1 := BState_bound_constBit b st
      have h2 := ih (constBit b st).2
      simp only [List.length_cons] at *
      omega

lemma notBits_length (xs : List ℕ) (st : BState) : (notBits xs st).1.length = xs.length := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => rw [notBits_cons]; exact congrArg Nat.succ (ih _)

lemma BState_bound_notBits (xs : List ℕ) (st : BState) :
    (notBits xs st).2.1 = st.1 + xs.length ∧ (notBits xs st).2.2.length = st.2.length + 2 * xs.length := by
  induction xs generalizing st with
  | nil => simp [notBits]
  | cons x xs ih =>
      rw [notBits_cons]; dsimp only
      have h1 := BState_bound_notBit x st
      have h2 := ih (notBit x st).2
      simp only [List.length_cons] at *
      omega

lemma BState_bound_addBitsAux (xs ys : List ℕ) (cin : ℕ) (st : BState) (h : xs.length = ys.length) :
    (addBitsAux xs ys cin st).2.1 = st.1 + 5 * xs.length ∧
    (addBitsAux xs ys cin st).2.2.length = st.2.length + 8 * xs.length := by
  induction xs generalizing ys cin st with
  | nil => cases ys with
      | nil => simp [addBitsAux]
      | cons _ _ => simp at h
  | cons x xs ih => cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          rw [addBitsAux_cons]; dsimp only
          have h1 := BState_bound_fullAdder x y cin st
          have h2 := ih ys (fullAdder x y cin st).1.2 (fullAdder x y cin st).2 h
          simp only [List.length_cons] at *
          omega

lemma BState_bound_subLtBits (xs ys : List ℕ) (st : BState) (h : xs.length = ys.length) :
    (subLtBits xs ys st).2.1 = st.1 + 6 * xs.length + 2 ∧
    (subLtBits xs ys st).2.2.length ≤ st.2.length + 10 * xs.length + 3 := by
  dsimp only [subLtBits]
  have h1 := BState_bound_notBits ys st
  have h2 := BState_bound_constBit true (notBits ys st).2
  have hn : (notBits ys st).1.length = ys.length := notBits_length ys st
  have h3 := BState_bound_addBitsAux xs (notBits ys st).1 (constBit true (notBits ys st).2).1
    (constBit true (notBits ys st).2).2 (h.trans hn.symm)
  have h4 := BState_bound_notBit (addBitsAux xs (notBits ys st).1 (constBit true (notBits ys st).2).1
    (constBit true (notBits ys st).2).2).1.2 (addBitsAux xs (notBits ys st).1
      (constBit true (notBits ys st).2).1 (constBit true (notBits ys st).2).2).2
  omega

lemma BState_bound_muxBits (sel : ℕ) (xs ys : List ℕ) (st : BState) (h : xs.length = ys.length) :
    (muxBits sel xs ys st).2.1 = st.1 + 3 * xs.length ∧
    (muxBits sel xs ys st).2.2.length = st.2.length + 5 * xs.length := by
  induction xs generalizing ys st with
  | nil => cases ys with
      | nil => simp [muxBits]
      | cons _ _ => simp at h
  | cons x xs ih => cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          rw [muxBits_cons]; dsimp only
          have h1 := BState_bound_muxBit sel x y st
          have h2 := ih ys (muxBit sel x y st).2 h
          simp only [List.length_cons] at *
          omega

/-! `mulBits` -/

lemma mulBits_spec (xs ys : List ℕ) (st : BState)
    (hxs : ∀ x ∈ xs, x < st.1) (hys : ∀ y ∈ ys, y < st.1) :
    (mulBits xs ys st).1.length = xs.length + ys.length ∧
    (∀ w ∈ (mulBits xs ys st).1, w < (mulBits xs ys st).2.1) ∧
    (mulBits xs ys st).2.1 ≤ st.1 + 1 + 8 * xs.length * (xs.length + ys.length) ∧
    (mulBits xs ys st).2.2.length ≤ st.2.length + 1 + 13 * xs.length * (xs.length + ys.length) ∧
    BInv st (mulBits xs ys st).2 (fun σ σ' =>
      bitsVal σ' (mulBits xs ys st).1 = bitsVal σ xs * bitsVal σ ys) := by
  by_cases hnil : xs = []
  · subst hnil
    simp only [mulBits, List.isEmpty_nil, ↓reduceIte]
    obtain ⟨hz, hcz⟩ := constBit_spec false st
    have hb := BState_bound_constBit false st
    refine ⟨by simp, fun w hw => ?_, by simp [hb.1], by simp [hb.2],
      BInv_weaken hcz fun σ σ' hq => ?_⟩
    · rw [List.mem_replicate] at hw; exact hw.2 ▸ hz
    · rw [bitsVal_replicate_false _ _ hq, bitsVal_nil, zero_mul]
  · have hxs_pos : 1 ≤ xs.length := List.length_pos_of_ne_nil hnil
    set cz := constBit false st
    set z0 := cz.1
    set ysPad := ys ++ List.replicate xs.length z0
    set L := ysPad.length
    set acc0 := List.replicate L z0
    have hL_eq : L = xs.length + ys.length := by
      dsimp only [L, ysPad]; simp [List.length_replicate, add_comm]
    have h1L : 1 ≤ L := by omega
    obtain ⟨hz0_lt, hcz⟩ := constBit_spec false st
    have hcz_bnd := BState_bound_constBit false st
    have hfold : ∀ (ls : List ℕ), ls.length ≤ xs.length → (∀ x ∈ ls, x < st.1) →
        let res := ls.foldl (mulBitsStep z0 ysPad) (acc0, cz.2)
        res.1.length = L ∧
        (∀ w ∈ res.1, w < res.2.1) ∧
        res.2.1 = cz.2.1 + 8 * L * ls.length ∧
        res.2.2.length = cz.2.2.length + 13 * L * ls.length ∧
        BInv cz.2 res.2 (fun σ σ' =>
          σ z0 = false →
          (∀ y ∈ ys, σ y = σ y) →
          bitsVal σ' res.1 = bitsVal σ ls.reverse * bitsVal σ ys) := by
      intro ls
      induction ls using List.reverseRecOn with
      | nil =>
          intro _ _
          refine ⟨by simp [acc0], fun w hw => ?_, by simp, by simp,
            BInv_weaken (BInv_refl_eq cz.2) ?_⟩
          · simp only [List.foldl_nil] at hw
            rw [List.mem_replicate] at hw; rw [hw.2]; exact hz0_lt
          · rintro σ σ' rfl hz0 _
            simp only [List.foldl_nil, acc0]
            rw [bitsVal_replicate_false _ z0 hz0, List.reverse_nil, bitsVal_nil, zero_mul]
      | append_singleton ls x ih =>
          intro hlen hmem
          have hlen_pre : ls.length ≤ xs.length := by simp at hlen; omega
          have hmem_pre : ∀ a ∈ ls, a < st.1 := fun a ha => hmem a (List.mem_append_left [x] ha)
          have hx_lt : x < st.1 := hmem x (List.mem_append_right ls (List.mem_singleton_self x))
          obtain ⟨hl_pre, hm_pre, hw_pre, hg_pre, hi_pre⟩ := ih hlen_pre hmem_pre
          set r_pre := ls.foldl (mulBitsStep z0 ysPad) (acc0, cz.2)
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [mulBitsStep]
          set shifted := z0 :: r_pre.1.take (L - 1)
          have hsh_len : shifted.length = L := by
            dsimp only [shifted]; rw [List.length_cons, List.length_take_of_le (by omega)]; omega
          have hsh_mem : ∀ w ∈ shifted, w < r_pre.2.1 := by
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact lt_of_lt_of_le hz0_lt hi_pre.1
            · exact hm_pre w (List.mem_of_mem_take hw)
          have hyp_mem : ∀ w ∈ ysPad, w < r_pre.2.1 := by
            intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact lt_of_lt_of_le (lt_of_lt_of_le (hys w hw) hcz.1) hi_pre.1
            · rw [List.mem_replicate] at hw; exact hw.2 ▸ lt_of_lt_of_le hz0_lt hi_pre.1
          have hz0_pre : z0 < r_pre.2.1 := lt_of_lt_of_le hz0_lt hi_pre.1
          have hx_pre : x < r_pre.2.1 := lt_of_lt_of_le (lt_of_lt_of_le hx_lt hcz.1) hi_pre.1
          set added := addBitsAux shifted ysPad z0 r_pre.2
          obtain ⟨ha_len, ha_mem, _, hi_add⟩ :=
            addBitsAux_spec shifted ysPad z0 r_pre.2 hsh_len hsh_mem hyp_mem hz0_pre
          have hb_add := BState_bound_addBitsAux shifted ysPad z0 r_pre.2 hsh_len
          set muxed := muxBits x added.1.1 shifted added.2
          obtain ⟨hm_len, hm_mem, hi_mux⟩ := muxBits_spec x added.1.1 shifted added.2
            ha_len (lt_of_lt_of_le hx_pre hi_add.1) ha_mem
            (fun w hw => lt_of_lt_of_le (hsh_mem w hw) hi_add.1)
          have hb_mux := BState_bound_muxBits x added.1.1 shifted added.2 ha_len
          refine ⟨hm_len.trans (ha_len.trans hsh_len), hm_mem, ?_, ?_, ?_⟩
          · rw [hb_mux.1, hb_add.1, ha_len, hsh_len, hw_pre, List.length_append, List.length_singleton]
            ring
          · rw [hb_mux.2, hb_add.2, ha_len, hsh_len, hg_pre, List.length_append, List.length_singleton]
            ring
          · refine BInv_weaken (BInv_trans (BInv_trans hi_pre hi_add) hi_mux) ?_
            rintro σ₁ σ₃ ⟨σ₂, h12, _, h23, ⟨σm, h0m, _, hm2, hqm, hq_add⟩, hq_mux⟩ hz0₁ _
            have hz0m : σm z0 = false := by rw [h0m z0 hz0_lt]; exact hz0₁
            have hx_m : σm x = σ₁ x := h0m x (lt_of_lt_of_le hx_lt hcz.1)
            have hx_2 : σ₂ x = σ₁ x := by rw [hm2 x hx_pre]; exact hx_m
            have hsh_m : bitsVal σm shifted = 2 * bitsVal σm r_pre.1 := by
              have hval_lt : bitsVal σm r_pre.1 < 2 ^ (L - 1) := by
                rw [hqm hz0₁ (fun _ _ => rfl)]
                have hls_len : ls.length ≤ xs.length - 1 := by simp at hlen; omega
                have hrev_lt : bitsVal σ₁ ls.reverse < 2 ^ (xs.length - 1) :=
                  lt_of_lt_of_le (by simpa [List.length_reverse] using bitsVal_lt σ₁ ls.reverse)
                    (Nat.pow_le_pow_right (by norm_num) hls_len)
                have hys_lt : bitsVal σ₁ ys < 2 ^ ys.length := bitsVal_lt σ₁ ys
                have hmul := Nat.mul_lt_mul_of_lt_of_lt hrev_lt hys_lt
                rw [← pow_add, show xs.length - 1 + ys.length = L - 1 by rw [hL_eq]; omega] at hmul
                exact hmul
              dsimp only [shifted]
              rw [bitsVal_take_cons_eq hz0m h1L, bitsVal_take_eq_of_lt σm r_pre.1 (L - 1) hval_lt]
            have hsh_2 : bitsVal σ₂ shifted = bitsVal σm shifted :=
              bitsVal_congr fun w hw => hm2 w (hsh_mem w hw)
            have hys_m : bitsVal σm ysPad = bitsVal σ₁ ys := by
              dsimp only [ysPad]
              rw [bitsVal_append', bitsVal_replicate_false _ z0 hz0m, mul_zero, add_zero]
              exact bitsVal_congr fun y hy => h0m y (lt_of_lt_of_le (hys y hy) hcz.1)
            have hadd_2 : bitsVal σ₂ added.1.1 = bitsVal σm shifted + bitsVal σ₁ ys := by
              have hlt_L : bitsVal σm shifted + bitsVal σ₁ ys < 2 ^ L := by
                rw [hsh_m, hqm hz0₁ (fun _ _ => rfl)]
                have hls_len : ls.length + 1 ≤ xs.length := by simp at hlen; omega
                have hrev_lt : bitsVal σ₁ ls.reverse ≤ 2 ^ ls.length - 1 := by
                  have := bitsVal_lt σ₁ ls.reverse; rw [List.length_reverse] at this; omega
                have hys_lt : bitsVal σ₁ ys ≤ 2 ^ ys.length - 1 := by
                  have := bitsVal_lt σ₁ ys; omega
                have hle : (2 * bitsVal σ₁ ls.reverse + 1) * bitsVal σ₁ ys ≤
                    (2 ^ (ls.length + 1) - 1) * (2 ^ ys.length - 1) := by
                  apply Nat.mul_le_mul
                  · have : 1 ≤ 2 ^ ls.length := Nat.one_le_two_pow
                    rw [pow_succ']; omega
                  · exact hys_lt
                have hlt1 : (2 ^ (ls.length + 1) - 1) * (2 ^ ys.length - 1) <
                    2 ^ (ls.length + 1) * 2 ^ ys.length :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (by have : 1 ≤ 2 ^ (ls.length + 1) := Nat.one_le_two_pow; omega)
                    (by have : 1 ≤ 2 ^ ys.length := Nat.one_le_two_pow; omega)
                rw [← pow_add] at hlt1
                have hpow_le : 2 ^ (ls.length + 1 + ys.length) ≤ 2 ^ L :=
                  Nat.pow_le_pow_right (by norm_num) (by rw [hL_eq]; omega)
                have hmul_eq : 2 * (bitsVal σ₁ ls.reverse * bitsVal σ₁ ys) + bitsVal σ₁ ys =
                    (2 * bitsVal σ₁ ls.reverse + 1) * bitsVal σ₁ ys := by ring
                omega
              have hcarry : σ₂ added.1.2 = false := by
                by_contra hnt
                have hct : σ₂ added.1.2 = true := Bool.eq_true_of_not_eq_false hnt
                have hq_eq : bitsVal σ₂ added.1.1 + 2 ^ L = bitsVal σm shifted + bitsVal σ₁ ys := by
                  have h1 := hq_add
                  rw [hsh_len, hys_m, hz0m, hct] at h1
                  simpa using h1
                omega
              rw [hsh_len, hys_m, hz0m, hcarry] at hq_add
              simpa using hq_add
            rw [hq_mux, hx_2, hadd_2, hsh_2, hsh_m, hqm hz0₁ (fun _ _ => rfl),
              bitsVal_rev_append_singleton]
            cases σ₁ x <;> simp <;> ring
    have hrev_len : xs.reverse.length ≤ xs.length := by simp
    have hrev_mem : ∀ x ∈ xs.reverse, x < st.1 := fun x hx => hxs x (List.mem_reverse.mp hx)
    obtain ⟨hl_f, hm_f, hw_f, hg_f, hi_f⟩ := hfold xs.reverse hrev_len hrev_mem
    have hmul_eq : mulBits xs ys st = xs.reverse.foldl (mulBitsStep z0 ysPad) (acc0, cz.2) := by
      dsimp only [mulBits]; rw [if_neg (by simp [hnil])]
    rw [hmul_eq]
    refine ⟨hl_f.trans hL_eq, hm_f, ?_, ?_, BInv_weaken (BInv_trans hcz hi_f) ?_⟩
    · have hcz_w : cz.2.1 = st.1 + 1 := hcz_bnd.1
      have hcomm : 8 * (xs.length + ys.length) * xs.length = 8 * xs.length * (xs.length + ys.length) := by ring
      rw [hw_f, hcz_w, hL_eq, List.length_reverse, hcomm]
    · have hcz_g : cz.2.2.length ≤ st.2.length + 1 := hcz_bnd.2
      have hcomm : 13 * (xs.length + ys.length) * xs.length = 13 * xs.length * (xs.length + ys.length) := by ring
      rw [hg_f, hL_eq, List.length_reverse, hcomm]
      omega
    · rintro σ σ₂ ⟨σ₁, h01, _, h12, hq1, hq2⟩
      have hxs1 : bitsVal σ₁ xs = bitsVal σ xs := bitsVal_congr fun x hx => h01 x (hxs x hx)
      have hys1 : bitsVal σ₁ ys = bitsVal σ ys := bitsVal_congr fun y hy => h01 y (hys y hy)
      have hres := hq2 hq1 (fun _ _ => rfl)
      simp only [List.reverse_reverse] at hres
      rw [hres, hxs1, hys1]

/-! `divModConstBits` (returns `(qBits, rBits)` with `q = A / N`, `r = A % N`) -/

lemma divModConstBits_spec (aBits : List ℕ) (nBits : List Bool) (st : BState)
    (hN_pos : 1 ≤ boolsVal nBits) (ha : ∀ a ∈ aBits, a < st.1) :
    let res := divModConstBits aBits nBits st
    res.1.1.length = aBits.length ∧
    res.1.2.length = nBits.length ∧
    (∀ q ∈ res.1.1, q < res.2.1) ∧
    (∀ r ∈ res.1.2, r < res.2.1) ∧
    res.2.1 ≤ st.1 + 1 + nBits.length + aBits.length * (9 * nBits.length + 9) ∧
    res.2.2.length ≤ st.2.length + 1 + nBits.length + aBits.length * (15 * nBits.length + 15) ∧
    BInv st res.2 (fun σ σ' =>
      bitsVal σ' res.1.1 = bitsVal σ aBits / boolsVal nBits ∧
      bitsVal σ' res.1.2 = bitsVal σ aBits % boolsVal nBits) := by
  set W := nBits.length
  set N := boolsVal nBits
  have hN_lt : N < 2 ^ W := boolsVal_lt nBits
  set cz := constBit false st
  set z0 := cz.1
  obtain ⟨hz0_lt, hcz⟩ := constBit_spec false st
  have hcz_b := BState_bound_constBit false st
  set nConst := constBits nBits cz.2
  obtain ⟨hn_len, hn_mem, hn_inv⟩ := constBits_spec nBits cz.2
  have hn_b := BState_bound_constBits nBits cz.2
  set nExt := nConst.1 ++ [z0]
  have hnExt_len : nExt.length = W + 1 := by
    dsimp only [nExt, W]; rw [List.length_append, List.length_singleton, hn_len]
  have hnExt_mem : ∀ w ∈ nExt, w < nConst.2.1 := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hn_mem w hw
    · rw [List.mem_singleton] at hw; exact hw ▸ lt_of_lt_of_le hz0_lt hn_inv.1
  set rem0 := List.replicate W z0
  have hfold : ∀ (ls : List ℕ), (∀ a ∈ ls, a < st.1) →
      let res := ls.foldl (divModStep z0 nExt) (([], rem0), nConst.2)
      res.1.1.length = ls.length ∧
      res.1.2.length = W ∧
      (∀ q ∈ res.1.1, q < res.2.1) ∧
      (∀ r ∈ res.1.2, r < res.2.1) ∧
      res.2.1 = nConst.2.1 + ls.length * (9 * W + 9) ∧
      res.2.2.length ≤ nConst.2.2.length + ls.length * (15 * W + 15) ∧
      BInv nConst.2 res.2 (fun σ σ' =>
        σ z0 = false →
        bitsVal σ nConst.1 = N →
        bitsVal σ' res.1.2 < N ∧
        bitsVal σ ls.reverse = bitsVal σ' res.1.1 * N + bitsVal σ' res.1.2) := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil =>
        intro _
        refine ⟨rfl, by simp [rem0], by simp, fun r hr => ?_, by simp, by simp,
          BInv_weaken (BInv_refl_eq nConst.2) ?_⟩
        · simp only [List.foldl_nil] at hr
          rw [List.mem_replicate] at hr; rw [hr.2]; exact lt_of_lt_of_le hz0_lt hn_inv.1
        · rintro σ σ' rfl hz0 _
          simp only [List.foldl_nil, rem0, bitsVal_nil, zero_mul, zero_add]
          rw [bitsVal_replicate_false _ z0 hz0]
          exact ⟨hN_pos, rfl⟩
    | append_singleton ls b ih =>
        intro hmem
        have hmem_pre : ∀ a ∈ ls, a < st.1 := fun a ha => hmem a (List.mem_append_left [b] ha)
        have hb_lt : b < st.1 := hmem b (List.mem_append_right ls (List.mem_singleton_self b))
        obtain ⟨hl_q, hl_r, hm_q, hm_r, hw_pre, hg_pre, hi_pre⟩ := ih hmem_pre
        set r_pre := ls.foldl (divModStep z0 nExt) (([], rem0), nConst.2)
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [divModStep]
        have hW_eq : nExt.length - 1 = W := by rw [hnExt_len]; omega
        set remExt := b :: r_pre.1.2
        have hremExt_len : remExt.length = nExt.length := by
          simp [remExt, hl_r, hnExt_len]
        have hremExt_mem : ∀ w ∈ remExt, w < r_pre.2.1 := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact lt_of_lt_of_le (lt_of_lt_of_le hb_lt (hcz.1.trans hn_inv.1)) hi_pre.1
          · exact hm_r w hw
        have hnExt_mem_pre : ∀ w ∈ nExt, w < r_pre.2.1 :=
          fun w hw => lt_of_lt_of_le (hnExt_mem w hw) hi_pre.1
        set sub := subLtBits remExt nExt r_pre.2
        obtain ⟨hs_len, hs_mem, hlt_lt, hi_sub⟩ :=
          subLtBits_spec remExt nExt r_pre.2 hremExt_len hremExt_mem hnExt_mem_pre
        have hb_sub := BState_bound_subLtBits remExt nExt r_pre.2 hremExt_len
        have htake1_len : (remExt.take (nExt.length - 1)).length = W := by
          rw [hW_eq, List.length_take_of_le (by rw [hremExt_len, hnExt_len]; omega)]
        have htake2_len : (sub.1.1.take (nExt.length - 1)).length = W := by
          rw [hW_eq, List.length_take_of_le (by rw [hs_len, hremExt_len, hnExt_len]; omega)]
        set rem := muxBits sub.1.2 (remExt.take (nExt.length - 1)) (sub.1.1.take (nExt.length - 1)) sub.2
        obtain ⟨hmux_len, hmux_mem, hi_mux⟩ := muxBits_spec sub.1.2
          (remExt.take (nExt.length - 1)) (sub.1.1.take (nExt.length - 1)) sub.2
          (htake1_len.trans htake2_len.symm) hlt_lt
          (fun w hw => lt_of_lt_of_le (hremExt_mem w (List.mem_of_mem_take hw)) hi_sub.1)
          (fun w hw => hs_mem w (List.mem_of_mem_take hw))
        have hb_mux := BState_bound_muxBits sub.1.2 (remExt.take (nExt.length - 1))
          (sub.1.1.take (nExt.length - 1)) sub.2 (htake1_len.trans htake2_len.symm)
        set qbit := notBit sub.1.2 rem.2
        obtain ⟨hqbit_lt, hi_qbit⟩ := notBit_spec (st := rem.2) (lt_of_lt_of_le hlt_lt hi_mux.1)
        have hb_qbit := BState_bound_notBit sub.1.2 rem.2
        refine ⟨by rw [List.length_cons, hl_q, List.length_append, List.length_singleton],
          hmux_len.trans htake1_len, ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hqbit_lt
          · exact lt_of_lt_of_le (hm_q q hq) (hi_sub.1.trans (hi_mux.1.trans hi_qbit.1))
        · intro r hr
          exact lt_of_lt_of_le (hmux_mem r hr) hi_qbit.1
        · rw [hb_qbit.1, hb_mux.1, htake1_len, hb_sub.1, hremExt_len, hnExt_len, hw_pre,
            List.length_append, List.length_singleton]
          ring
        · have hb_s2 : sub.2.2.length ≤ r_pre.2.2.length + 10 * remExt.length + 3 := hb_sub.2
          have hdist : (ls.length + 1) * (15 * W + 15) = ls.length * (15 * W + 15) + (15 * W + 15) := by ring
          rw [hb_qbit.2, hb_mux.2, htake1_len]
          rw [hremExt_len, hnExt_len] at hb_s2
          rw [List.length_append, List.length_singleton, hdist]
          omega
        · refine BInv_weaken (BInv_trans (BInv_trans (BInv_trans hi_pre hi_sub) hi_mux) hi_qbit) ?_
          rintro σ₁ σ₄ ⟨σ₃, h13, _, h34, ⟨σ₂, h12, _, h23, ⟨σm, h0m, _, hm2, hqm, hq_sub⟩, hq_mux⟩, hq_qbit⟩
            hz0₁ hnConst₁
          obtain ⟨hrem_lt, hdiv_pre⟩ := hqm hz0₁ hnConst₁
          have hz0m : σm z0 = false := by rw [h0m z0 (lt_of_lt_of_le hz0_lt hn_inv.1)]; exact hz0₁
          have hnExt_val : bitsVal σm nExt = N := by
            dsimp only [nExt]
            rw [bitsVal_append', bitsVal_cons, bitsVal_nil, hz0m]
            simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
            rw [← hnConst₁]
            exact bitsVal_congr fun w hw => h0m w (hn_mem w hw)
          have hremExt_val : bitsVal σm remExt = (if σ₁ b then 1 else 0) + 2 * bitsVal σm r_pre.1.2 := by
            dsimp only [remExt]
            rw [bitsVal_cons, h0m b (lt_of_lt_of_le hb_lt (hcz.1.trans hn_inv.1))]
          have hlt2_m : σ₂ sub.1.2 = decide (bitsVal σm remExt < N) := by
            rw [hq_sub.1, hnExt_val]
          have hlt3_2 : σ₃ sub.1.2 = σ₂ sub.1.2 := h23 sub.1.2 hlt_lt
          have hb_4 : σ₄ qbit.1 = !σ₂ sub.1.2 := by rw [hq_qbit, hlt3_2]
          have hrem4 : bitsVal σ₄ rem.1 = bitsVal σ₃ rem.1 :=
            bitsVal_congr fun r hr => h34 r (hmux_mem r hr)
          have hrem3 : bitsVal σ₃ rem.1 =
              if σ₂ sub.1.2 then bitsVal σ₂ (remExt.take (nExt.length - 1))
              else bitsVal σ₂ (sub.1.1.take (nExt.length - 1)) := hq_mux
          have htake1_2 : bitsVal σ₂ (remExt.take (nExt.length - 1)) =
              bitsVal σm (remExt.take (nExt.length - 1)) :=
            bitsVal_congr fun w hw => hm2 w (hremExt_mem w (List.mem_of_mem_take hw))
          have hq4_list : bitsVal σ₄ (qbit.1 :: r_pre.1.1) =
              (if σ₄ qbit.1 then 1 else 0) + 2 * bitsVal σm r_pre.1.1 := by
            rw [bitsVal_cons]
            congr 1; congr 1
            exact bitsVal_congr fun q hq => by
              rw [h34 q (lt_of_lt_of_le (hm_q q hq) (hi_sub.1.trans hi_mux.1)),
                  h23 q (lt_of_lt_of_le (hm_q q hq) hi_sub.1),
                  hm2 q (hm_q q hq)]
          have hrev_b : bitsVal σ₁ (ls ++ [b]).reverse =
              (if σ₁ b then 1 else 0) + 2 * bitsVal σ₁ ls.reverse :=
            bitsVal_rev_append_singleton σ₁ ls b
          rw [hrem4, hrem3, htake1_2, hq4_list, hb_4, hlt2_m]
          by_cases hcmp : bitsVal σm remExt < N
          · have htake_eq : bitsVal σm (remExt.take (nExt.length - 1)) = bitsVal σm remExt := by
              rw [hW_eq]
              exact bitsVal_take_eq_of_lt σm remExt W (lt_of_lt_of_le hcmp hN_lt.le)
            simp only [hcmp, decide_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true, zero_add]
            rw [hrev_b, htake_eq, hremExt_val, hdiv_pre]
            exact ⟨by rwa [hremExt_val] at hcmp, by ring⟩
          · have hge : N ≤ bitsVal σm remExt := Nat.le_of_not_lt hcmp
            have hdiff_eq : bitsVal σ₂ sub.1.1 = bitsVal σm remExt - N := by
              have h := hq_sub.2 (by rw [hnExt_val]; exact hge)
              rwa [hnExt_val] at h
            have hdiff_lt : bitsVal σ₂ sub.1.1 < 2 ^ W := by
              rw [hdiff_eq]
              have : bitsVal σm remExt < 2 * N := by rw [hremExt_val]; cases σ₁ b <;> simp <;> omega
              omega
            have htake_eq : bitsVal σ₂ (sub.1.1.take (nExt.length - 1)) = bitsVal σ₂ sub.1.1 := by
              rw [hW_eq]
              exact bitsVal_take_eq_of_lt σ₂ sub.1.1 W hdiff_lt
            simp only [hcmp, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            rw [hrev_b, htake_eq, hdiff_eq, hremExt_val, hdiv_pre]
            have hsub_lt' : (if σ₁ b then 1 else 0) + 2 * bitsVal σm r_pre.1.2 - N < N := by
              rw [hremExt_val] at hcmp; cases σ₁ b <;> simp at hcmp ⊢ <;> omega
            refine ⟨hsub_lt', ?_⟩
            rw [hremExt_val] at hge
            cases hb : σ₁ b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_add] at hge ⊢
            · have hmul2 : (1 + 2 * bitsVal σm r_pre.1.1) * N = N + 2 * (bitsVal σm r_pre.1.1 * N) := by ring
              rw [mul_add, hmul2]; omega
            · have hmul2 : (1 + 2 * bitsVal σm r_pre.1.1) * N = N + 2 * (bitsVal σm r_pre.1.1 * N) := by ring
              rw [mul_add, hmul2]; omega
  have hrev_mem : ∀ a ∈ aBits.reverse, a < st.1 := fun a h => ha a (List.mem_reverse.mp h)
  obtain ⟨hl_q, hl_r, hm_q, hm_r, hw_f, hg_f, hi_f⟩ := hfold aBits.reverse hrev_mem
  have hdiv_eq : divModConstBits aBits nBits st =
      aBits.reverse.foldl (divModStep z0 nExt) (([], rem0), nConst.2) := rfl
  rw [hdiv_eq]
  refine ⟨by rw [hl_q, List.length_reverse], hl_r, hm_q, hm_r, ?_, ?_,
    BInv_weaken (BInv_trans (BInv_trans hcz hn_inv) hi_f) ?_⟩
  · have hczw : cz.2.1 = st.1 + 1 := hcz_b.1
    have hnw : nConst.2.1 = cz.2.1 + nBits.length := hn_b.1
    rw [hw_f, hnw, hczw, List.length_reverse]
  · have hczg : cz.2.2.length ≤ st.2.length + 1 := hcz_b.2
    have hng : nConst.2.2.length ≤ cz.2.2.length + nBits.length := hn_b.2
    have hfin : (aBits.reverse.foldl (divModStep z0 nExt) (([], rem0), nConst.2)).2.2.length ≤
        nConst.2.2.length + aBits.length * (15 * nBits.length + 15) := by
      rw [← @List.length_reverse _ aBits]; exact hg_f
    exact Nat.le_trans hfin (Nat.add_le_add_right (by omega) _)
  · rintro σ σ₃ ⟨σ₂, h02, _, h23, ⟨σ₁, h01, _, h12, hq1, hq2⟩, hq3⟩
    have hz02 : σ₂ z0 = false := by rw [h12 z0 hz0_lt]; exact hq1
    have ha2 : bitsVal σ₂ aBits = bitsVal σ aBits :=
      bitsVal_congr fun a h => by rw [h12 a (lt_of_lt_of_le (ha a h) hcz.1), h01 a (ha a h)]
    obtain ⟨hr_lt, hmul_eq⟩ := hq3 hz02 hq2
    simp only [List.reverse_reverse, ha2] at hmul_eq
    have hdiv : bitsVal σ aBits / N = bitsVal σ₃ (aBits.reverse.foldl (divModStep z0 nExt) (([], rem0), nConst.2)).1.1 := by
      rw [hmul_eq, mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hr_lt, add_zero]
    have hmod : bitsVal σ aBits % N = bitsVal σ₃ (aBits.reverse.foldl (divModStep z0 nExt) (([], rem0), nConst.2)).1.2 := by
      rw [hmul_eq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    exact ⟨hdiv.symm, hmod.symm⟩

/-! `roundDivConstBits`: computes `((a * N + 2^(t-1)) / 2^t) % 2^W` in `W` bits -/

/-! `shiftModConstBits`: computes `if y < N then (y ± (j % N)) % N else y` in `W` bits -/

def shiftRGate (d : ℕ) (g : RGate) : RGate :=
  (g.1, g.2.1 + d, g.2.2.1 + d, g.2.2.2 + d)

lemma RGate.Valid_shift {n s₀ d : ℕ} {g : RGate} (hg : g.Valid n s₀) :
    (shiftRGate d g).Valid (n + d) (s₀ + d) := by
  simp only [shiftRGate, RGate.Valid] at hg ⊢
  rcases hg with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl ⟨h0, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h0, by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨h0, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)

lemma shiftRGate_eval_add (d : ℕ) (g : RGate) (σ : ℕ → Bool) (i : ℕ) :
    (shiftRGate d g).eval σ (i + d) = g.eval (fun j => σ (j + d)) i := by
  dsimp only [RGate.eval, shiftRGate]
  split_ifs with h0 h1 h2
  · by_cases hai : i = g.2.1
    · subst hai; simp
    · simp [hai, show i + d ≠ g.2.1 + d by omega]
  · by_cases hai : i = g.2.2.1
    · subst hai; simp [add_comm]
    · simp [hai, show i + d ≠ g.2.2.1 + d by omega]
  · by_cases hai : i = g.2.2.2
    · subst hai; simp [add_comm]
    · simp [hai, show i + d ≠ g.2.2.2 + d by omega]
  · rfl

lemma shiftRGate_eval_lt (d : ℕ) (g : RGate) (σ : ℕ → Bool) {i : ℕ} (hi : i < d) :
    (shiftRGate d g).eval σ i = σ i := by
  dsimp only [RGate.eval, shiftRGate]
  split_ifs <;> simp [show i ≠ g.2.1 + d by omega, show i ≠ g.2.2.1 + d by omega,
    show i ≠ g.2.2.2 + d by omega]

lemma evalRaw_shift_add (d : ℕ) (gs : List RGate) (σ : ℕ → Bool) (i : ℕ) :
    evalRaw (gs.map (shiftRGate d)) σ (i + d) = evalRaw gs (fun j => σ (j + d)) i := by
  induction gs generalizing σ with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalRaw_cons, ih]
      congr 1; funext j; exact shiftRGate_eval_add d g σ j

lemma evalRaw_shift_lt (d : ℕ) (gs : List RGate) (σ : ℕ → Bool) {i : ℕ} (hi : i < d) :
    evalRaw (gs.map (shiftRGate d)) σ i = σ i := by
  induction gs generalizing σ with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalRaw_cons, ih, shiftRGate_eval_lt d g σ hi]

lemma evalRaw_zipWith_cnot {out tgt : List ℕ} (hlen : out.length = tgt.length)
    (hnodup : tgt.Nodup) (hdisj : ∀ o ∈ out, ∀ t ∈ tgt, o ≠ t) (σ : ℕ → Bool) :
    (∀ k (hk : k < tgt.length),
      evalRaw (List.zipWith rgCnot out tgt) σ tgt[k] =
        xor (σ tgt[k]) (σ (out[k]'(hlen ▸ hk)))) ∧
    (∀ i, i ∉ tgt → evalRaw (List.zipWith rgCnot out tgt) σ i = σ i) := by
  induction out generalizing tgt σ with
  | nil =>
      cases tgt with
      | nil => simp [evalRaw]
      | cons _ _ => simp at hlen
  | cons o out ih =>
      cases tgt with
      | nil => simp at hlen
      | cons t tgt =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hnodup' : tgt.Nodup := (List.nodup_cons.mp hnodup).2
          have ht_not : t ∉ tgt := (List.nodup_cons.mp hnodup).1
          have hdisj' : ∀ o' ∈ out, ∀ t' ∈ tgt, o' ≠ t' :=
            fun o' ho t' ht => hdisj o' (List.mem_cons_of_mem o ho) t' (List.mem_cons_of_mem t ht)
          have heval1 : ∀ i, (rgCnot o t).eval σ i = if i = t then xor (σ t) (σ o) else σ i := by
            intro i; simp [RGate.eval, rgCnot]; split_ifs with h <;> simp [h]
          rw [List.zipWith_cons_cons, evalRaw_cons]
          obtain ⟨ih_k, ih_not⟩ := ih hlen hnodup' hdisj' ((rgCnot o t).eval σ)
          constructor
          · intro k hk
            cases k with
            | zero =>
                simp only [List.getElem_cons_zero]
                rw [ih_not t ht_not, heval1 t, if_pos rfl]
            | succ k =>
                have hk' : k < tgt.length := by simp at hk; omega
                simp only [List.getElem_cons_succ]
                rw [ih_k k hk']
                have htk_ne : tgt[k] ≠ t := fun heq => ht_not (heq ▸ List.getElem_mem hk')
                have hok_ne : out[k]'(hlen ▸ hk') ≠ t :=
                  hdisj _ (List.mem_cons_of_mem o (List.getElem_mem (hlen ▸ hk'))) t List.mem_cons_self
                rw [heval1 tgt[k], heval1 (out[k]'(hlen ▸ hk')), if_neg htk_ne, if_neg hok_ne]
          · intro i hi
            have hi_ne : i ≠ t := fun heq => hi (heq ▸ List.mem_cons_self)
            have hi_not : i ∉ tgt := fun hm => hi (List.mem_cons_of_mem t hm)
            rw [ih_not i hi_not, heval1 i, if_neg hi_ne]

lemma valid_zipWith_cnot {n : ℕ} {out tgt : List ℕ}
    (hout : ∀ o ∈ out, o < n) (htgt : ∀ t ∈ tgt, t < n)
    (hdisj : ∀ o ∈ out, ∀ t ∈ tgt, o ≠ t) :
    ∀ g ∈ List.zipWith rgCnot out tgt, g.Valid n 0 := by
  intro g hg
  rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩
  have hko : k < out.length := by simp at hk; exact hk.1
  have hkt : k < tgt.length := by simp at hk; exact hk.2
  simp only [List.getElem_zipWith, rgCnot]
  have ho_mem : out[k] ∈ out := List.getElem_mem hko
  have ht_mem : tgt[k] ∈ tgt := List.getElem_mem hkt
  exact Or.inr (Or.inl ⟨rfl, hout _ ho_mem, Nat.zero_le _, htgt _ ht_mem, hdisj _ ho_mem _ ht_mem⟩)

lemma valid_swapPairsRaw {n : ℕ} {xs ys : List ℕ}
    (hxs : ∀ x ∈ xs, x < n) (hys : ∀ y ∈ ys, y < n)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) :
    ∀ g ∈ swapPairsRaw xs ys, g.Valid n 0 := by
  intro g hg
  rw [swapPairsRaw, List.mem_flatten] at hg
  rcases hg with ⟨l, hl, hg⟩
  rcases List.mem_iff_getElem.mp hl with ⟨k, hk, rfl⟩
  have hkx : k < xs.length := by simp at hk; exact hk.1
  have hky : k < ys.length := by simp at hk; exact hk.2
  have hx_mem : xs[k] ∈ xs := List.getElem_mem hkx
  have hy_mem : ys[k] ∈ ys := List.getElem_mem hky
  have hne : xs[k] ≠ ys[k] := hdisj _ hx_mem _ hy_mem
  have hx := hxs _ hx_mem
  have hy := hys _ hy_mem
  simp only [List.getElem_zipWith, swapPairGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨rfl, hx, Nat.zero_le _, hy, hne⟩)
  · exact Or.inr (Or.inl ⟨rfl, hy, Nat.zero_le _, hx, hne.symm⟩)
  · exact Or.inr (Or.inl ⟨rfl, hx, Nat.zero_le _, hy, hne⟩)

lemma swapPairGates_length (xs ys : List ℕ) (h : xs.length = ys.length) :
    (swapPairsRaw xs ys).length = 3 * xs.length := by
  induction xs generalizing ys with
  | nil => cases ys with
      | nil => simp [swapPairsRaw]
      | cons _ _ => simp at h
  | cons x xs ih => cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          have hi := ih ys h
          simp only [swapPairsRaw, List.zipWith_cons_cons, List.flatten_cons, List.length_append,
            swapPairGates, List.length_cons, List.length_nil] at hi ⊢
          omega

lemma evalRaw_swapPairGates {a b : ℕ} (hne : a ≠ b) (σ : ℕ → Bool) :
    (evalRaw (swapPairGates a b) σ a = σ b) ∧
    (evalRaw (swapPairGates a b) σ b = σ a) ∧
    (∀ i, i ≠ a → i ≠ b → evalRaw (swapPairGates a b) σ i = σ i) := by
  simp only [swapPairGates, evalRaw_cons, evalRaw_nil, RGate.eval, rgCnot]
  refine ⟨?_, ?_, ?_⟩
  · simp [hne, hne.symm]; cases σ a <;> cases σ b <;> decide
  · simp [hne, hne.symm]
  · intro i hia hib; simp [hia, hib]

lemma evalRaw_swapPairsRaw {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hnx : xs.Nodup) (hny : ys.Nodup) (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) (σ : ℕ → Bool) :
    (∀ k (hk : k < xs.length),
      evalRaw (swapPairsRaw xs ys) σ xs[k] = σ (ys[k]'(hlen ▸ hk)) ∧
      evalRaw (swapPairsRaw xs ys) σ (ys[k]'(hlen ▸ hk)) = σ xs[k]) ∧
    (∀ i, i ∉ xs → i ∉ ys → evalRaw (swapPairsRaw xs ys) σ i = σ i) := by
  induction xs generalizing ys σ with
  | nil =>
      cases ys with
      | nil => simp [swapPairsRaw, evalRaw]
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hnx' := (List.nodup_cons.mp hnx).2
          have hx_not := (List.nodup_cons.mp hnx).1
          have hny' := (List.nodup_cons.mp hny).2
          have hy_not := (List.nodup_cons.mp hny).1
          have hdisj' : ∀ x' ∈ xs, ∀ y' ∈ ys, x' ≠ y' :=
            fun x' hx y' hy => hdisj x' (List.mem_cons_of_mem x hx) y' (List.mem_cons_of_mem y hy)
          have hxy : x ≠ y := hdisj x List.mem_cons_self y List.mem_cons_self
          have hx_ny : x ∉ ys := fun h => absurd rfl (hdisj x List.mem_cons_self x (List.mem_cons_of_mem y h))
          have hy_nx : y ∉ xs := fun h => absurd rfl (hdisj y (List.mem_cons_of_mem x h) y List.mem_cons_self)
          have happ : swapPairsRaw (x :: xs) (y :: ys) = swapPairGates x y ++ swapPairsRaw xs ys := rfl
          rw [happ, evalRaw_append]
          obtain ⟨hsp_x, hsp_y, hsp_other⟩ := evalRaw_swapPairGates hxy σ
          obtain ⟨ih_k, ih_not⟩ := ih hlen hnx' hny' hdisj' (evalRaw (swapPairGates x y) σ)
          constructor
          · intro k hk
            cases k with
            | zero =>
                simp only [List.getElem_cons_zero]
                rw [ih_not x hx_not hx_ny, ih_not y hy_nx hy_not, hsp_x, hsp_y]
                exact ⟨rfl, rfl⟩
            | succ k =>
                have hk' : k < xs.length := by simp at hk; omega
                simp only [List.getElem_cons_succ]
                obtain ⟨h1, h2⟩ := ih_k k hk'
                have hxk_nx : xs[k] ≠ x := fun h => hx_not (h ▸ List.getElem_mem hk')
                have hxk_ny : xs[k] ≠ y := hdisj _ (List.mem_cons_of_mem x (List.getElem_mem hk')) y List.mem_cons_self
                have hyk_nx : ys[k]'(hlen ▸ hk') ≠ x :=
                  (hdisj x List.mem_cons_self _ (List.mem_cons_of_mem y (List.getElem_mem (hlen ▸ hk')))).symm
                have hyk_ny : ys[k]'(hlen ▸ hk') ≠ y := fun h => hy_not (h ▸ List.getElem_mem (hlen ▸ hk'))
                rw [h1, h2, hsp_other _ hxk_nx hxk_ny, hsp_other _ hyk_nx hyk_ny]
                exact ⟨rfl, rfl⟩
          · intro i hix hiy
            have hix' : i ∉ xs := fun h => hix (List.mem_cons_of_mem x h)
            have hiy' : i ∉ ys := fun h => hiy (List.mem_cons_of_mem y h)
            have hix_ne : i ≠ x := fun h => hix (h ▸ List.mem_cons_self)
            have hiy_ne : i ≠ y := fun h => hiy (h ▸ List.mem_cons_self)
            rw [ih_not i hix' hiy', hsp_other i hix_ne hiy_ne]

/-! `xorComputeShifted`: XORs `d`-shifted `gs₀` outputs into `tgt < d` and uncomputes scratch ≥ d -/

lemma valid_bennettCircuit {s₀ M : ℕ} {inWires outF outFinv : List ℕ} {gsF gsFinv : List RGate}
    (hs₀ : s₀ ≤ M) (hin : ∀ w ∈ inWires, w < s₀)
    (hgsF : ∀ g ∈ gsF, g.Valid M s₀) (houtF : ∀ o ∈ outF, o < M)
    (hgsFinv : ∀ g ∈ gsFinv, g.Valid M s₀) (houtFinv : ∀ o ∈ outFinv, o < M) :
    ∀ g ∈ bennettCircuit inWires outF gsF outFinv gsFinv M, g.Valid (M + inWires.length) 0 := by
  intro g hg
  set tmp := (List.range inWires.length).map (· + M)
  have htmp_mem : ∀ w ∈ tmp, M ≤ w ∧ w < M + inWires.length := by
    intro w hw; rcases List.mem_map.mp hw with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk; omega
  have hMle : M ≤ M + inWires.length := Nat.le_add_right M _
  have hdisj_in_tmp : ∀ x ∈ inWires, ∀ y ∈ tmp, x ≠ y := by
    intro x hx y hy; have := hin x hx; have := (htmp_mem y hy).1; omega
  have hdisj_outF_tmp : ∀ o ∈ outF, ∀ y ∈ tmp, o ≠ y := by
    intro o ho y hy; have := houtF o ho; have := (htmp_mem y hy).1; omega
  have hdisj_outFi_tmp : ∀ o ∈ outFinv, ∀ y ∈ tmp, o ≠ y := by
    intro o ho y hy; have := houtFinv o ho; have := (htmp_mem y hy).1; omega
  simp only [bennettCircuit, List.mem_append, List.mem_reverse] at hg
  rcases hg with ((hg | hg) | hg)
  · rcases hg with (hg | hg) | hg
    · exact RGate.Valid_mono (hgsF g hg) hMle (Nat.zero_le _)
    · exact valid_zipWith_cnot (fun o ho => lt_of_lt_of_le (houtF o ho) hMle)
        (fun y hy => (htmp_mem y hy).2) hdisj_outF_tmp g hg
    · exact RGate.Valid_mono (hgsF g hg) hMle (Nat.zero_le _)
  · exact valid_swapPairsRaw (fun x hx => lt_of_lt_of_le (hin x hx) (hs₀.trans hMle))
      (fun y hy => (htmp_mem y hy).2) hdisj_in_tmp g hg
  · rcases hg with (hg | hg) | hg
    · exact RGate.Valid_mono (hgsFinv g hg) hMle (Nat.zero_le _)
    · exact valid_zipWith_cnot (fun o ho => lt_of_lt_of_le (houtFinv o ho) hMle)
        (fun y hy => (htmp_mem y hy).2) hdisj_outFi_tmp g hg
    · exact RGate.Valid_mono (hgsFinv g hg) hMle (Nat.zero_le _)

lemma evalRaw_stage_xor_uncompute {s₀ M : ℕ} (_ : s₀ ≤ M)
    {gs : List RGate} (hgs : ∀ g ∈ gs, g.Valid M s₀)
    {out tmp : List ℕ} (hlen : out.length = tmp.length) (hnodup : tmp.Nodup)
    (hout : ∀ o ∈ out, o < M) (htmp : ∀ t ∈ tmp, M ≤ t)
    (σ : ℕ → Bool) :
    let stage := gs ++ List.zipWith rgCnot out tmp ++ gs.reverse
    (∀ i, i < M → evalRaw stage σ i = σ i) ∧
    (∀ k (hk : k < tmp.length), evalRaw stage σ tmp[k] = xor (σ tmp[k]) (evalRaw gs σ (out[k]'(hlen ▸ hk)))) ∧
    (∀ i, M ≤ i → i ∉ tmp → evalRaw stage σ i = σ i) := by
  dsimp only
  rw [evalRaw_append, evalRaw_append]
  set σ₁ := evalRaw gs σ
  set σ₂ := evalRaw (List.zipWith rgCnot out tmp) σ₁
  have hgs0 : ∀ g ∈ gs, g.Valid M 0 := fun g hg => RGate.Valid_mono (hgs g hg) le_rfl (Nat.zero_le _)
  have hdisj : ∀ o ∈ out, ∀ t ∈ tmp, o ≠ t :=
    fun o ho t ht => by have := hout o ho; have := htmp t ht; omega
  obtain ⟨hcnot_k, hcnot_not⟩ := evalRaw_zipWith_cnot hlen hnodup hdisj σ₁
  have hσ₂_ltM : ∀ i, i < M → σ₂ i = σ₁ i :=
    fun i hi => hcnot_not i (fun ht => by have := htmp i ht; omega)
  have hrev_congr : ∀ i, i < M → evalRaw gs.reverse σ₂ i = σ i := by
    intro i hi
    have h_eq := evalRaw_congr_lt gs.reverse (fun g hg => hgs0 g (List.mem_reverse.mp hg)) σ₂ σ₁ hσ₂_ltM i hi
    rw [h_eq, evalRaw_reverse gs hgs0]
  have hrev_ge : ∀ i, M ≤ i → evalRaw gs.reverse σ₂ i = σ₂ i :=
    fun i hi => evalRaw_ge gs.reverse (fun g hg => hgs0 g (List.mem_reverse.mp hg)) σ₂ hi
  refine ⟨hrev_congr, ?_, ?_⟩
  · intro k hk
    have htk : M ≤ tmp[k] := htmp _ (List.getElem_mem hk)
    rw [hrev_ge _ htk]
    have htk_eq : σ₁ tmp[k] = σ tmp[k] := evalRaw_ge gs hgs0 σ htk
    dsimp only [σ₂]
    rw [hcnot_k k hk, htk_eq]
  · intro i hi hnot
    have hge1 : σ₁ i = σ i := evalRaw_ge gs hgs0 σ hi
    rw [hrev_ge i hi]
    dsimp only [σ₂]
    rw [hcnot_not i hnot, hge1]

lemma evalRaw_bennettCircuit (Good : (ℕ → Bool) → Prop) {s₀ M : ℕ} (hs₀ : s₀ ≤ M)
    {inWires outF outFinv : List ℕ} {gsF gsFinv : List RGate}
    (hin : ∀ w ∈ inWires, w < s₀) (hnodup : inWires.Nodup)
    (hF : ∀ g ∈ gsF, g.Valid M s₀) (houtF : ∀ o ∈ outF, o < M) (hlenF : outF.length = inWires.length)
    (hFi : ∀ g ∈ gsFinv, g.Valid M s₀) (houtFi : ∀ o ∈ outFinv, o < M) (hlenFi : outFinv.length = inWires.length)
    (f : (ℕ → Bool) → List Bool)
    (hf_len : ∀ σ, (f σ).length = inWires.length)
    (hF_sem : ∀ σ, Good σ → (∀ i, s₀ ≤ i → σ i = false) →
      ∀ k (hk : k < inWires.length),
        evalRaw gsF σ (outF[k]'(hlenF ▸ hk)) = (f σ)[k]'(by rw [hf_len]; exact hk))
    (hFi_sem : ∀ σ, (∀ i, s₀ ≤ i → σ i = false) →
      ∀ (σ₀ : ℕ → Bool), Good σ₀ → (∀ i, s₀ ≤ i → σ₀ i = false) →
      (∀ i, i < s₀ → i ∉ inWires → σ i = σ₀ i) →
      (∀ k (hk : k < inWires.length), σ inWires[k] = (f σ₀)[k]'(by rw [hf_len]; exact hk)) →
      ∀ k (hk : k < inWires.length),
        evalRaw gsFinv σ (outFinv[k]'(hlenFi ▸ hk)) = σ₀ inWires[k])
    (σ : ℕ → Bool) (hg : Good σ) (hzero : ∀ i, s₀ ≤ i → σ i = false) :
    (∀ k (hk : k < inWires.length),
      evalRaw (bennettCircuit inWires outF gsF outFinv gsFinv M) σ inWires[k] =
        (f σ)[k]'(by rw [hf_len]; exact hk)) ∧
    (∀ i, i < s₀ → i ∉ inWires →
      evalRaw (bennettCircuit inWires outF gsF outFinv gsFinv M) σ i = σ i) ∧
    (∀ i, s₀ ≤ i →
      evalRaw (bennettCircuit inWires outF gsF outFinv gsFinv M) σ i = false) := by
  set tmp := (List.range inWires.length).map (· + M)
  have htmp_len : tmp.length = inWires.length := by simp [tmp]
  have htmp_nodup : tmp.Nodup :=
    List.Nodup.map (fun a b h => by omega) List.nodup_range
  have htmp_ge : ∀ t ∈ tmp, M ≤ t := by
    intro t ht; rcases List.mem_map.mp ht with ⟨k, _, rfl⟩; omega
  have hdisj_in_tmp : ∀ x ∈ inWires, ∀ y ∈ tmp, x ≠ y :=
    fun x hx y hy => by have := hin x hx; have := htmp_ge y hy; omega
  set σ₁ := evalRaw (gsF ++ List.zipWith rgCnot outF tmp ++ gsF.reverse) σ
  set σ₂ := evalRaw (swapPairsRaw inWires tmp) σ₁
  set σ₃ := evalRaw (gsFinv ++ List.zipWith rgCnot outFinv tmp ++ gsFinv.reverse) σ₂
  have hben_eq : evalRaw (bennettCircuit inWires outF gsF outFinv gsFinv M) σ = σ₃ := by
    dsimp only [bennettCircuit, σ₃, σ₂, σ₁, tmp]
    rw [evalRaw_append]; congr 1; rw [evalRaw_append]
  obtain ⟨h1_lt, h1_tmp, h1_ge⟩ := evalRaw_stage_xor_uncompute hs₀ hF
    (hlenF.trans htmp_len.symm) htmp_nodup houtF htmp_ge σ
  obtain ⟨h2_sw, h2_other⟩ := evalRaw_swapPairsRaw htmp_len.symm hnodup htmp_nodup hdisj_in_tmp σ₁
  obtain ⟨h3_lt, h3_tmp, h3_ge⟩ := evalRaw_stage_xor_uncompute hs₀ hFi
    (hlenFi.trans htmp_len.symm) htmp_nodup houtFi htmp_ge σ₂
  have hσ₂_zero : ∀ i, s₀ ≤ i → i ∉ tmp → σ₂ i = false := by
    intro i hi hnot
    have hin_not : i ∉ inWires := fun hm => absurd (hin i hm) (not_lt.mpr hi)
    dsimp only [σ₂]; rw [h2_other i hin_not hnot]
    by_cases hiM : i < M
    · exact (h1_lt i hiM).trans (hzero i hi)
    · exact (h1_ge i (Nat.le_of_not_lt hiM) hnot).trans (hzero i hi)
  set σ₂' : ℕ → Bool := fun i => if i < M then σ₂ i else false
  have hσ₂'_zero : ∀ i, s₀ ≤ i → σ₂' i = false := by
    intro i hi
    dsimp only [σ₂']
    split_ifs with hM
    · refine hσ₂_zero i hi (fun ht => by have := htmp_ge i ht; omega)
    · rfl
  have hσ₂_eq_ltM : ∀ i, i < M → σ₂ i = σ₂' i := fun i hi => by simp [σ₂', hi]
  have hgsFi0 : ∀ g ∈ gsFinv, g.Valid M 0 :=
    fun g hg => RGate.Valid_mono (hFi g hg) le_rfl (Nat.zero_le _)
  have hσ₂_other : ∀ i, i < s₀ → i ∉ inWires → σ₂' i = σ i := by
    intro i hi hnot
    have hiM : i < M := lt_of_lt_of_le hi hs₀
    have hnt : i ∉ tmp := fun ht => by have := htmp_ge i ht; omega
    simp only [σ₂', if_pos hiM]
    dsimp only [σ₂]; rw [h2_other i hnot hnt]
    exact h1_lt i hiM
  have hσ₂_in : ∀ k (hk : k < inWires.length),
      σ₂' inWires[k] = (f σ)[k]'(by rw [hf_len]; exact hk) := by
    intro k hk
    have hiM : inWires[k] < M := lt_of_lt_of_le (hin _ (List.getElem_mem hk)) hs₀
    simp only [σ₂', if_pos hiM]
    have hk_tmp : k < tmp.length := htmp_len.symm ▸ hk
    dsimp only [σ₂]; rw [(h2_sw k hk).1]
    dsimp only [σ₁]; rw [h1_tmp k hk_tmp]
    have htmp0 : σ tmp[k] = false := hzero _ (hs₀.trans (htmp_ge _ (List.getElem_mem hk_tmp)))
    rw [htmp0, Bool.false_xor]
    exact hF_sem σ hg hzero k hk
  rw [hben_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hiM : inWires[k] < M := lt_of_lt_of_le (hin _ (List.getElem_mem hk)) hs₀
    dsimp only [σ₃]; rw [h3_lt _ hiM, hσ₂_eq_ltM _ hiM]
    exact hσ₂_in k hk
  · intro i hi hnot
    have hiM : i < M := lt_of_lt_of_le hi hs₀
    dsimp only [σ₃]; rw [h3_lt i hiM, hσ₂_eq_ltM i hiM, hσ₂_other i hi hnot]
  · intro i hi
    by_cases htmp_mem : i ∈ tmp
    · rcases List.mem_iff_getElem.mp htmp_mem with ⟨k, hk, rfl⟩
      have hk_in : k < inWires.length := htmp_len ▸ hk
      dsimp only [σ₃]; rw [h3_tmp k hk]
      have h_congr := evalRaw_congr_lt gsFinv hgsFi0 σ₂ σ₂' hσ₂_eq_ltM _ (houtFi _ (List.getElem_mem (hlenFi ▸ hk_in)))
      rw [h_congr, hFi_sem σ₂' hσ₂'_zero σ hg hzero hσ₂_other hσ₂_in k hk_in]
      dsimp only [σ₂]; rw [(h2_sw k hk_in).2]
      dsimp only [σ₁]; rw [h1_lt _ (lt_of_lt_of_le (hin _ (List.getElem_mem hk_in)) hs₀), Bool.xor_self]
    · by_cases hiM : i < M
      · dsimp only [σ₃]; rw [h3_lt i hiM, hσ₂_eq_ltM i hiM, hσ₂'_zero i hi]
      · have hMle : M ≤ i := Nat.le_of_not_lt hiM
        dsimp only [σ₃]; rw [h3_ge i hMle htmp_mem, hσ₂_zero i hi htmp_mem]

lemma bitsVal_getElem_eq_testBit (σ : ℕ → Bool) (ws : List ℕ) (k : ℕ) (hk : k < ws.length) :
    σ ws[k] = Nat.testBit (bitsVal σ ws) k := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
      rw [bitsVal_cons]
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero, Nat.testBit_zero]
          cases hσ : σ w <;> simp [Nat.add_mod, Nat.mul_mod]
      | succ k' =>
          simp only [List.getElem_cons_succ, Nat.testBit_succ]
          have hdiv : ((if σ w then 1 else 0) + 2 * bitsVal σ ws) / 2 = bitsVal σ ws := by
            cases hσ : σ w <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] <;> omega
          rw [hdiv]
          exact ih k' (by simpa using hk)

lemma bitsVal_eq_of_testBit (σ : ℕ → Bool) (ws : List ℕ) (v : ℕ) (hv : v < 2 ^ ws.length)
    (h : ∀ k (hk : k < ws.length), σ ws[k] = Nat.testBit v k) :
    bitsVal σ ws = v := by
  induction ws generalizing v with
  | nil => simp at hv; simp [bitsVal, hv]
  | cons w ws ih =>
      rw [bitsVal_cons]
      have hv2 : v / 2 < 2 ^ ws.length := by
        simp only [List.length_cons, pow_succ'] at hv; omega
      have ih' := ih (v / 2) hv2 fun k hk => by
        rw [← Nat.testBit_succ]
        exact h (k + 1) (Nat.succ_lt_succ hk)
      have h0 := h 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero, Nat.testBit_zero] at h0
      rw [ih']
      rcases Nat.mod_two_eq_zero_or_one v with hm | hm
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at h0
        simp [h0]; omega
      · simp only [hm, decide_true, ↓reduceIte] at h0
        simp [h0]; omega


end SortToolbox.Engine
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical
namespace SortToolbox
open Engine

def Ready (w m : ℕ) (x : Wires) := x.length = w ∧ ∀ i ∈ x, i < m

lemma Ready.mono {w m n : ℕ} {x : Wires} (h : Ready w m x) (hm : m ≤ n) : Ready w n x :=
  ⟨h.1,fun i hi => lt_of_lt_of_le (h.2 i hi) hm⟩

lemma zeros_ready (cap : List Bool) {z m : ℕ} (hz : z < m) : Ready cap.length m (zeros cap z) := by
  refine ⟨by simp [zeros],?_⟩
  intro i hi; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; exact hz

lemma zeros_value (cap : List Bool) {z : ℕ} (s : ℕ → Bool) (hz : s z = false) :
    bitsVal s (zeros cap z) = 0 := by
  induction cap with
  | nil => rfl
  | cons b bs ih => simp [zeros,List.map_cons,bitsVal,hz] at ih ⊢; exact ih

def WordResult (cap : List Bool) (z : ℕ) (st : BState) (p : Wires × BState)
    (v : (ℕ → Bool) → ℕ) : Prop :=
  Ready cap.length p.2.1 p.1 ∧
  p.2.1 ≤ st.1 + allowance cap.length ∧
  p.2.2.length ≤ st.2.length + allowance cap.length ∧
  BInv st p.2 (fun s t => s z = false → bitsVal t p.1 = v s)

lemma lit_ok (cap : List Bool) (z n : ℕ) (st : BState) :
    WordResult cap z st (Lit cap n st) (fun _ => n % 2^cap.length) := by
  unfold Lit WordResult
  obtain ⟨hl,hm,hi⟩ := constBits_spec (natToBools cap n) st
  obtain ⟨hb,hg⟩ := BState_bound_constBits (natToBools cap n) st
  rw [natToBools_length] at hl hb hg
  refine ⟨⟨hl,hm⟩,?_,?_, BInv_weaken hi fun s t ht _ => ht.trans (boolsVal_natToBools cap n)⟩ <;>
    unfold allowance <;> nlinarith

lemma add_ok (cap : List Bool) {z : ℕ} {st : BState} (hz : z < st.1) {x y : Wires}
    (hx : Ready cap.length st.1 x) (hy : Ready cap.length st.1 y) :
    WordResult cap z st (Add x y z st) (fun s => (bitsVal s x + bitsVal s y) % 2^cap.length) := by
  have he := hx.1.trans hy.1.symm
  obtain ⟨hl,hm,_,hi⟩ := addBitsAux_spec x y z st he hx.2 hy.2 hz
  obtain ⟨hb,hg⟩ := BState_bound_addBitsAux x y z st he
  rw [hx.1] at hl hb hg
  refine ⟨⟨hl,hm⟩,?_,?_,BInv_weaken hi ?_⟩
  · dsimp [Add,allowance]; nlinarith
  · dsimp [Add,allowance]; nlinarith
  · intro s t ht h0
    simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hx.1] at ht
    have hh := bitsVal_lt t (addBitsAux x y z st).1.1
    rw [hl] at hh
    change bitsVal t (addBitsAux x y z st).1.1 = (bitsVal s x + bitsVal s y) % 2^cap.length
    rw [← ht, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]

lemma mul_ok (cap : List Bool) (z : ℕ) {st : BState} {x y : Wires}
    (hx : Ready cap.length st.1 x) (hy : Ready cap.length st.1 y) :
    WordResult cap z st (Mul cap x y st) (fun s => (bitsVal s x * bitsVal s y) % 2^cap.length) := by
  obtain ⟨hl,hm,hb,hg,hi⟩ := mulBits_spec x y st hx.2 hy.2
  rw [hx.1,hy.1] at hl hb hg
  refine ⟨⟨by simp [Mul,hl],fun i h => hm i (List.mem_of_mem_take h)⟩,?_,?_,
    BInv_weaken hi fun s t ht _ => (bitsVal_take t _ _).trans (congrArg (· % 2^cap.length) ht)⟩
  · dsimp [Mul,allowance]; nlinarith
  · dsimp [Mul,allowance]; nlinarith

lemma qr_ok (quo : Bool) (cap : List Bool) (z n : ℕ) {st : BState} {x : Wires}
    (hp : 0 < n) (hn : n < 2^cap.length) (hx : Ready cap.length st.1 x) :
    WordResult cap z st (QuotRem quo cap x n st)
      (fun s => if quo then bitsVal s x / n else bitsVal s x % n) := by
  have hv : boolsVal (natToBools cap n) = n := (boolsVal_natToBools _ _).trans (Nat.mod_eq_of_lt hn)
  obtain ⟨h1,h2,m1,m2,hb,hg,hi⟩ := divModConstBits_spec x (natToBools cap n) st (by rw [hv]; exact hp) hx.2
  rw [natToBools_length] at h2 hb hg
  rw [hx.1] at h1 hb hg
  refine ⟨?_,?_,?_,?_⟩
  · cases quo <;> first | exact ⟨h1,m1⟩ | exact ⟨h2,m2⟩
  · dsimp [QuotRem,allowance]; nlinarith
  · dsimp [QuotRem,allowance]; nlinarith
  · apply BInv_weaken hi
    intro s t ht _
    cases quo <;> simp [QuotRem,ht.1,ht.2,hv]

lemma cond_ok (cap : List Bool) (z : ℕ) {st : BState} {x y a b : Wires}
    (hx : Ready cap.length st.1 x) (hy : Ready cap.length st.1 y)
    (ha : Ready cap.length st.1 a) (hb : Ready cap.length st.1 b) :
    WordResult cap z st (Cond x y a b st)
      (fun s => if bitsVal s x < bitsVal s y then bitsVal s a else bitsVal s b) := by
  have he := hx.1.trans hy.1.symm
  have hab := ha.1.trans hb.1.symm
  obtain ⟨_,_,hlt,hi⟩ := subLtBits_spec x y st he hx.2 hy.2
  obtain ⟨hc,hg⟩ := BState_bound_subLtBits x y st he
  let p := subLtBits x y st
  obtain ⟨hl,hm,hj⟩ := muxBits_spec p.1.2 a b p.2 hab hlt (ha.mono hi.1).2 (hb.mono hi.1).2
  obtain ⟨hc',hg'⟩ := BState_bound_muxBits p.1.2 a b p.2 hab
  change p.2.1 = _ at hc
  change p.2.2.length ≤ _ at hg
  rw [hx.1] at hc hg
  rw [ha.1] at hl hc' hg'
  refine ⟨⟨hl,hm⟩,?_,?_,BInv_weaken (BInv_trans hi hj) ?_⟩
  · change (muxBits p.1.2 a b p.2).2.1 ≤ _; unfold allowance; nlinarith
  · change (muxBits p.1.2 a b p.2).2.2.length ≤ _; unfold allowance; nlinarith
  · rintro s t ⟨u,hu,_,_,hcnd,hmux⟩ _
    change bitsVal t (muxBits p.1.2 a b p.2).1 = _
    rw [hmux,show u p.1.2 = _ from hcnd.1,
      bitsVal_congr (fun i h => hu i (ha.2 i h)),bitsVal_congr (fun i h => hu i (hb.2 i h))]
    simp

lemma sub_ok (cap : List Bool) {z : ℕ} {st : BState} (hz : z < st.1) {x y : Wires}
    (hx : Ready cap.length st.1 x) (hy : Ready cap.length st.1 y) :
    WordResult cap z st (Sub cap z x y st) (fun s => bitsVal s x - bitsVal s y) := by
  have he := hx.1.trans hy.1.symm
  obtain ⟨hlen,hmem,hlt,hi⟩ := subLtBits_spec x y st he hx.2 hy.2
  obtain ⟨hc,hg⟩ := BState_bound_subLtBits x y st he
  let p := subLtBits x y st
  have hzero := zeros_ready cap (lt_of_lt_of_le hz hi.1)
  have he' : (zeros cap z).length = p.1.1.length := hzero.1.trans (hlen.trans hx.1).symm
  obtain ⟨hl,hm,hj⟩ := muxBits_spec p.1.2 (zeros cap z) p.1.1 p.2 he' hlt hzero.2 hmem
  obtain ⟨hc',hg'⟩ := BState_bound_muxBits p.1.2 (zeros cap z) p.1.1 p.2 he'
  change p.2.1 = _ at hc
  change p.2.2.length ≤ _ at hg
  rw [hx.1] at hc hg
  rw [hzero.1] at hl hc' hg'
  refine ⟨⟨hl,hm⟩,?_,?_,BInv_weaken (BInv_trans hi hj) ?_⟩
  · change (muxBits p.1.2 (zeros cap z) p.1.1 p.2).2.1 ≤ _; unfold allowance; nlinarith
  · change (muxBits p.1.2 (zeros cap z) p.1.1 p.2).2.2.length ≤ _; unfold allowance; nlinarith
  · rintro s t ⟨u,hu,_,_,hcnd,hmux⟩ h0
    change bitsVal t (muxBits p.1.2 (zeros cap z) p.1.1 p.2).1 = _
    rw [hmux,show u p.1.2 = _ from hcnd.1]
    by_cases hs : bitsVal s x < bitsVal s y
    · simp [hs,zeros_value cap u ((hu z hz).trans h0),Nat.sub_eq_zero_of_le hs.le]
    · simpa [hs] using hcnd.2 (Nat.le_of_not_lt hs)

end SortToolbox
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical
namespace SortToolbox
open Engine

def valStep (op : Step) (q L : ℕ) (v : List ℕ) : ℕ :=
  let get := fun i => v[i]?.getD 0
  match op with
  | .lit p => p.val q % 2^L
  | .add i j => (get i + get j) % 2^L
  | .sub i j => get i - get j
  | .mul i j => (get i * get j) % 2^L
  | .divmod quo i p => if quo then get i / p.val q else get i % p.val q
  | .cond i j a b => if get i < get j then get a else get b

def Step.Admissible (q L : ℕ) : Step → Prop
  | .divmod _ _ p => 0 < p.val q ∧ p.val q < 2^L
  | _ => True

def Available (L m : ℕ) (t : Table) := ∀ x ∈ t, Ready L m x

lemma Available.mono {L m n : ℕ} {t : Table} (h : Available L m t) (hm : m ≤ n) :
    Available L n t := fun x hx => (h x hx).mono hm

lemma avail_lookup {cap : List Bool} {m z : ℕ} (hz : z < m) {t : Table}
    (h : Available cap.length m t) (i : ℕ) : Ready cap.length m (t[i]?.getD (zeros cap z)) := by
  cases hh : t[i]? with
  | none => exact zeros_ready cap hz
  | some x => exact h x (List.mem_of_getElem? hh)

lemma word_lookup (cap : List Bool) {z : ℕ} (s : ℕ → Bool) (hz : s z = false) (t : Table) (i : ℕ) :
    (t.map (bitsVal s))[i]?.getD 0 = bitsVal s (t[i]?.getD (zeros cap z)) := by
  simp only [List.getElem?_map]
  cases t[i]? <;> simp [zeros_value cap s hz]

lemma word_change {L m : ℕ} {s u : ℕ → Bool} {t : Table}
   (h : Available L m t) (hs : ∀ i, i < m → u i = s i) : t.map (bitsVal u) = t.map (bitsVal s) := by
  apply List.map_congr_left
  intro x hx; exact bitsVal_congr (fun i hi => hs i ((h x hx).2 i hi))

lemma op_spec (op : Step) (q : ℕ) (cap : List Bool) {z : ℕ} {st : BState}
    (hz : z < st.1) {t : Table} (ht : Available cap.length st.1 t) (hOp : op.Admissible q cap.length) :
    WordResult cap z st (runStep op q cap z t st)
      (fun s => valStep op q cap.length (t.map (bitsVal s))) := by
  have lift (p : Wires × BState) (f g : (ℕ → Bool) → ℕ) (hh : WordResult cap z st p f)
      (he : ∀ s, s z = false → f s = g s) : WordResult cap z st p g := by
    obtain ⟨hr,hn,hg,hi⟩ := hh
    exact ⟨hr,hn,hg,BInv_weaken hi fun s u h0 h1 => (h0 h1).trans (he s h1)⟩
  have ok := avail_lookup hz ht
  cases op with
  | lit p => exact lit_ok _ _ _ _
  | add i j => apply lift _ _ _ (add_ok cap hz (ok i) (ok j)); intro s h; simp only [valStep,word_lookup cap s h]
  | sub i j => apply lift _ _ _ (sub_ok cap hz (ok i) (ok j)); intro s h; simp only [valStep,word_lookup cap s h]
  | mul i j => apply lift _ _ _ (mul_ok cap z (ok i) (ok j)); intro s h; simp only [valStep,word_lookup cap s h]
  | divmod quo i p =>
    apply lift _ _ _ (qr_ok quo cap z _ hOp.1 hOp.2 (ok i)); intro s h; simp only [valStep,word_lookup cap s h]
  | cond i j a b =>
    apply lift _ _ _ (cond_ok cap z (ok i) (ok j) (ok a) (ok b)); intro s h; simp only [valStep,word_lookup cap s h]

def runProg (q : ℕ) (cap : List Bool) (z : ℕ) : List Step → Table → BState → Table × BState
  | [], t, st => (t,st)
  | op :: ops, t, st =>
    let p := runStep op q cap z t st
    runProg q cap z ops (t ++ [p.1]) p.2

def valProg (q L : ℕ) : List Step → List ℕ → List ℕ
  | [], t => t
  | op :: ops, t => valProg q L ops (t ++ [valStep op q L t])

theorem prog_spec (ops : List Step) (q : ℕ) (cap : List Bool) {z : ℕ} {st : BState} {t : Table}
    (hz : z < st.1) (ht : Available cap.length st.1 t)
    (hok : ∀ op ∈ ops, op.Admissible q cap.length) :
    let p := runProg q cap z ops t st
    Available cap.length p.2.1 p.1 ∧
    p.2.1 ≤ st.1 + ops.length * allowance cap.length ∧
    p.2.2.length ≤ st.2.length + ops.length * allowance cap.length ∧
    BInv st p.2 (fun s u => s z = false →
      p.1.map (bitsVal u) = valProg q cap.length ops (t.map (bitsVal s))) := by
  induction ops generalizing st t with
  | nil =>
    refine ⟨ht,by simp [runProg],by simp [runProg],BInv_weaken (BInv_refl_eq st) ?_⟩
    intro s u he h0; rw [he]; rfl
  | cons op ops ih =>
    let p := runStep op q cap z t st
    obtain ⟨hr,hc,hg,hi⟩ := op_spec op q cap hz ht (hok op List.mem_cons_self)
    have ht' : Available cap.length p.2.1 (t ++ [p.1]) := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact (ht.mono hi.1) x h
      · rw [List.mem_singleton] at h; subst x; exact hr
    obtain ⟨hr',hc',hg',hi'⟩ := ih (lt_of_lt_of_le hz hi.1) ht' (fun o ho => hok o (List.mem_cons_of_mem op ho))
    refine ⟨hr',?_,?_,BInv_weaken (BInv_trans hi hi') ?_⟩
    · change (runProg q cap z ops (t ++ [p.1]) p.2).2.1 ≤ _
      change p.2.1 ≤ _ at hc; rw [List.length_cons,Nat.add_mul]; dsimp only [p] at *; omega
    · change (runProg q cap z ops (t ++ [p.1]) p.2).2.2.length ≤ _
      change p.2.2.length ≤ _ at hg; rw [List.length_cons,Nat.add_mul]; dsimp only [p] at *; omega
    · rintro s u ⟨v,hv,_,_,hstep,hprog⟩ h0
      rw [runProg]
      rw [hprog ((hv z hz).trans h0),valProg,List.map_append,List.map_singleton,word_change ht hv,hstep h0]

end SortToolbox
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicFrequency QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine
namespace ClockArith
def plain (hi : Bool) (w t a b j i : ℕ) : Bool :=
  if i< w then (if hi then b else a).testBit i else
  if i<2*w then (if hi then a else b).testBit (i-w) else
  if i< low w t then j.testBit (i-2*w) else false
lemma high_zero (hi : Bool) (w t a b j i : ℕ) (h : low w t≤ i) : plain hi w t a b j i=false := by
  have := h;unfold low at this;simp [plain,show ¬i< w by omega,show ¬i<2*w by omega,show ¬i< low w t by omega]
lemma active (hi : Bool) (w t a b j i : ℕ) (h : i< w) :
    plain hi w t a b j (slot hi w+i)=a.testBit i := by
  cases hi <;> simp [plain,slot,h,show ¬w+i< w by omega,show w+i<2*w by omega]
lemma timer (hi : Bool) (w t a b j i : ℕ) (h : i< t) :
    plain hi w t a b j (2*w+i)=j.testBit i := by
  simp [plain,low,show ¬2*w+i< w by omega,show ¬2*w+i<2*w by omega,h]
lemma inactive (hi : Bool) (w t a a' b j i : ℕ) (h : ¬(slot hi w≤ i ∧ i< slot hi w+w)) :
    plain hi w t a b j i=plain hi w t a' b j i := by
  cases hi <;> simp [slot] at h <;> simp only [plain,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> first | rfl | omega
lemma word_plain (hi : Bool) (w t N : ℕ) (a b : ZMod N) (j : ZMod (order t)) (i : Fin (host w t)) :
    word w t N (if hi then b else a) (if hi then a else b) j i=plain hi w t a.val b.val j.val i.val := by
  let u := if hi then b else a;let v := if hi then a else b
  have hu : u.val=(if hi then b.val else a.val) := by cases hi <;> rfl
  have hv : v.val=(if hi then a.val else b.val) := by cases hi <;> rfl
  by_cases H : i.val< w+w+t
  · simp only [word,padTo,dif_pos H,appendCode]
    by_cases h : i.val< w+w
    · rw [show (⟨i.val,H⟩:Fin (w+w+t))=Fin.castAdd t ⟨i.val,h⟩ from Fin.ext rfl,Fin.append_left]
      by_cases ha : i.val< w
      · rw [show (⟨i.val,h⟩:Fin (w+w))=Fin.castAdd w ⟨i.val,ha⟩ from Fin.ext rfl,Fin.append_left]
        change u.val.testBit i.val=_;simp [plain,ha,hu]
      · rw [show (⟨i.val,h⟩:Fin (w+w))=Fin.natAdd w ⟨i.val-w,by omega⟩ from Fin.ext (by simp;omega),Fin.append_right]
        change v.val.testBit (i.val-w)=_;simp [plain,ha,show i.val<2*w by omega,hv]
    · rw [show (⟨i.val,H⟩:Fin (w+w+t))=Fin.natAdd (w+w) ⟨i.val-(w+w),by omega⟩ from Fin.ext (by simp;omega),Fin.append_right]
      simp [zmodCode,plain,low,show ¬i.val< w by omega,show ¬i.val<2*w by omega,show i.val<2*w+t by omega,two_mul,H,h]
  · simp only [word,padTo,dif_neg H]
    exact (high_zero _ _ _ _ _ _ _ (by dsimp [low];omega)).symm
lemma word_ready (o len z : ℕ) (l : Str) (h : o+len≤ z) : Ready l.length (z+1) (inword o len z l) := by
  refine ⟨by simp [inword],?_⟩
  intro i hi;obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi;unfold addr;split <;> omega
lemma input_ready (hi : Bool) (w t : ℕ) (l : Str) : Available l.length (low w t+1) (inputs hi w t l) := by
  intro x h;simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl
  · apply word_ready;cases hi <;> simp [slot,low] <;> omega
  · exact word_ready _ _ _ _ le_rfl
lemma word_val (σ : ℕ → Bool) (o len zero v : ℕ) (l : Str) (h : len≤ l.length)
    (hv : v<2^len) (h0 : σ zero=false) (hσ : ∀ i,i< len → σ (o+i)=v.testBit i) :
    bitsVal σ (inword o len zero l)=v := by
  apply bitsVal_eq_of_testBit
  · simp only [inword,List.length_map,List.length_range];exact hv.trans_le (Nat.pow_le_pow_right (by decide) h)
  · intro k hk;simp only [inword,List.getElem_map,List.getElem_range,addr]
    split_ifs with hh
    · exact hσ k hh
    · rw [h0,Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
lemma input_val (hi : Bool) (w t a b j : ℕ) (l : Str) (hl : l.length=span w t) (ha : a<2^w) (hj : j<2^t) :
    (inputs hi w t l).map (bitsVal (plain hi w t a b j))=[a,j] := by
  have hz := high_zero hi w t a b j (low w t) le_rfl
  simp only [inputs,List.map_cons,List.map_nil]
  rw [word_val _ _ _ _ a _ (by rw [hl];dsimp [span,low];omega) ha hz (active hi w t a b j),
      word_val _ _ _ _ j _ (by rw [hl];dsimp [span,low];omega) hj hz (timer hi w t a b j)]
end ClockArith
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical SortToolbox SortToolbox.Engine
namespace ClockArith
def vals (q : ℕ → ℕ) (L : ℕ) : List (ℕ × Step) → List ℕ → List ℕ
  | [], t => t
  | op :: ops, t => vals q L ops (t ++ [valStep op.2 (q op.1) L t])

theorem spec_prog (ops : List (ℕ × Step)) (q : ℕ → ℕ) (cap : List Bool) {z : ℕ} {st : BState} {t : Table}
    (hz : z < st.1) (ht : Available cap.length st.1 t)
    (hok : ∀ op ∈ ops, op.2.Admissible (q op.1) cap.length) :
    let p := run q cap z ops t st
    Available cap.length p.2.1 p.1 ∧
    p.2.1 ≤ st.1 + ops.length * allowance cap.length ∧
    p.2.2.length ≤ st.2.length + ops.length * allowance cap.length ∧
    BInv st p.2 (fun s u => s z = false →
      p.1.map (bitsVal u) = vals q cap.length ops (t.map (bitsVal s))) := by
  induction ops generalizing st t with
  | nil =>
    refine ⟨ht,by simp [run],by simp [run],BInv_weaken (BInv_refl_eq st) ?_⟩
    intro s u he h0; rw [he]; rfl
  | cons op ops ih =>
    let p := runStep op.2 (q op.1) cap z t st
    obtain ⟨hr,hc,hg,hi⟩ := op_spec op.2 (q op.1) cap hz ht (hok op List.mem_cons_self)
    have ht' : Available cap.length p.2.1 (t ++ [p.1]) := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact (ht.mono hi.1) x h
      · rw [List.mem_singleton] at h; subst x; exact hr
    obtain ⟨hr',hc',hg',hi'⟩ := ih (lt_of_lt_of_le hz hi.1) ht' (fun o ho => hok o (List.mem_cons_of_mem op ho))
    refine ⟨hr',?_,?_,BInv_weaken (BInv_trans hi hi') ?_⟩
    · change (run q cap z ops (t ++ [p.1]) p.2).2.1 ≤ _
      change p.2.1 ≤ _ at hc; rw [List.length_cons,Nat.add_mul]; dsimp only [p] at *; omega
    · change (run q cap z ops (t ++ [p.1]) p.2).2.2.length ≤ _
      change p.2.2.length ≤ _ at hg; rw [List.length_cons,Nat.add_mul]; dsimp only [p] at *; omega
    · rintro s u ⟨v,hv,_,_,hstep,hprog⟩ h0
      rw [run]
      rw [hprog ((hv z hz).trans h0),vals,List.map_append,List.map_singleton,word_change ht hv,hstep h0]

end ClockArith
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicFrequency QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine
namespace ClockArith
def rounded (N M j : ℕ) := (2*N*j+M)/(2*M)
def amount (hi : Bool) (N M j : ℕ) := (if hi then j else rounded N M j)%N
def adjusted (hi inv : Bool) (N M a j : ℕ) :=
  let r := amount hi N M j
  (if inv then a+r else a+N-r)%N
lemma read_eq (N M : ℕ) [NeZero M] (j : ZMod M) : readout N M j=(rounded N M j.val:ℕ) := by
  have H : (0:ℝ)< M := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne M))
  have he : (N:ℝ)*j.val/M+1/2=((2*N*j.val+M:ℕ):ℝ)/(2*M:ℕ) := by push_cast;field_simp <;> ring
  have h : round ((N:ℝ)*j.val/M)=(rounded N M j.val:ℤ) := by
    rw [round_eq,he,Int.floor_div_natCast,Int.floor_natCast];simp [rounded,Int.natCast_ediv]
  simp only [readout,h,Int.cast_natCast]
def delta (hi : Bool) (N M : ℕ) (j : ZMod M) : ZMod N := if hi then (j.val:ZMod N) else readout N M j
lemma delta_val (hi : Bool) (N M : ℕ) [NeZero N] [NeZero M] (j : ZMod M) :
    (delta hi N M j).val=amount hi N M j.val := by cases hi <;> simp only [delta,amount,Bool.false_eq_true,if_false,if_true,read_eq,ZMod.val_natCast]
lemma adjusted_mod (hi inv : Bool) (N M : ℕ) [NeZero N] [NeZero M] (a : ZMod N) (j : ZMod M) :
    adjusted hi inv N M a.val j.val=(if inv then a+delta hi N M j else a-delta hi N M j).val := by
  let r := delta hi N M j
  have hh := delta_val hi N M j
  change r.val=amount hi N M j.val at hh
  unfold adjusted;rw [←hh];change _=(if inv then a+r else a-r).val
  cases inv
  · simp only [Bool.false_eq_true,if_false]
    have h : ((a.val+N-r.val:ℕ):ZMod N)=a-r := by
      rw [Nat.cast_sub (by have := ZMod.val_lt r;omega),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  · simp [ZMod.val_add]
lemma capacities (w t N a j : ℕ) (hn : N≤2^w) (ha : a< N) (hj : j<2^t) :
    let M := 2^t
    let Q := 2^(span w t)
    N< Q ∧ M< Q ∧ 2*M< Q ∧ j*N< Q ∧ j*N+j*N< Q ∧ j*N+j*N+M< Q ∧ a+N< Q ∧ a+(amount false N M j)< Q ∧ a+(amount true N M j)< Q := by
  let W := 2^w;let M := 2^t
  have hW : 1≤ W := Nat.two_pow_pos _
  have hM : 1≤ M := Nat.two_pow_pos _
  have e : 2^(span w t)=W*W*M*16 := by dsimp [span,low,W,M];rw [two_mul,pow_add,pow_add,pow_add];norm_num
  have hN : 0< N := by omega
  have hP : j*N≤ W*M := by exact (Nat.mul_le_mul hj.le hn).trans_eq (Nat.mul_comm _ _)
  have hWM : W≤ W*M := Nat.le_mul_of_pos_right _ hM
  have hMW : M≤ W*M := Nat.le_mul_of_pos_left _ hW
  have big : W*M≤ W*W*M := Nat.mul_le_mul_right M (Nat.le_mul_of_pos_left _ hW)
  have hf := Nat.mod_lt (if false then j else rounded N M j) hN
  have ht := Nat.mod_lt (if true then j else rounded N M j) hN
  dsimp only;rw [e];change N<_ ∧ M<_ ∧ 2*M<_ ∧ j*N<_ ∧ j*N+j*N<_ ∧ j*N+j*N+M<_ ∧ a+N<_ ∧ a+(amount false N M j)<_ ∧ a+(amount true N M j)<_
  change N≤ W at hn
  simp only [amount] at *
  omega
lemma op_ok (hi inv : Bool) (w t N : ℕ) (hN : 0< N) (hn : N≤2^w) :
    ∀ op∈ops hi inv,op.2.Admissible (params N (2^t) op.1) (span w t) := by
  have h := capacities w t N 0 0 hn hN (Nat.two_pow_pos t)
  obtain ⟨h1,h2,h3,_⟩ := h
  intro op ho
  simp only [ops,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with h|h|h|h|h|h|h|h|h|h <;> subst op <;> cases inv <;> simp [Step.Admissible,Parameter.val,params,hN,h1,h3]
lemma program_value (hi inv : Bool) (w t N a j : ℕ) (hn : N≤2^w) (ha : a< N) (hj : j<2^t) :
    ((vals (params N (2^t)) (span w t) (ops hi inv) [a,j])[11]?.getD 0)=adjusted hi inv N (2^t) a j := by
  obtain ⟨h1,h2,_,h4,h5,h6,h7,h8,h9⟩ := capacities w t N a j hn ha hj
  have he : j*N+j*N=2*N*j := by ring
  simp only [amount,rounded,Bool.false_eq_true,if_false,if_true] at h8 h9
  cases hi <;> cases inv <;>
    simp only [ops,vals,valStep,Parameter.val,params,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h4,
      Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,adjusted,amount,rounded,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,List.cons_append,List.nil_append,Bool.false_eq_true,if_false,if_true,
      show ¬(1:ℕ)=0 by decide,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,not_false_eq_true,↓reduceIte] <;>
    simp only [he,Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt h9]
end ClockArith
end
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicFrequency QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine
namespace ClockArith
lemma lookup_lt {w z M : ℕ} (hz : z< M) {T : Table} (hT : Available w M T) (a b : ℕ) :
    lookup z T a b< M := by
  unfold lookup
  cases h : T[a]? with
  | none => simp [hz]
  | some t =>
    simp only [Option.getD_some]
    cases he : t[b]? with
    | none => simpa using hz
    | some k => exact (hT t (List.mem_of_getElem? h)).2 k (List.mem_of_getElem? he)

lemma lookup_val {w z M : ℕ} (s : ℕ → Bool) (hz : s z=false) {T : Table} (hT : Available w M T)
    (a b : ℕ) (hb : b< w) :
    s (lookup z T a b)=((T.map (bitsVal s))[a]?.getD 0).testBit b := by
  by_cases ha : a< T.length
  · have hr := hT T[a] (List.getElem_mem ha)
    have hk : b< T[a].length := by rw [hr.1];exact hb
    simp only [lookup,List.getElem?_eq_getElem ha,Option.getD_some,List.getElem?_map,Option.map_some,
      List.getElem?_eq_getElem hk]
    exact bitsVal_getElem_eq_testBit s _ b hk
  · simp [lookup,List.getElem?_eq_none (Nat.le_of_not_lt ha),hz]

structure Cert (hi inv : Bool) (w t N : ℕ) (l : Str) (p : Wires × BState) : Prop where
  fits : low w t+1≤ p.2.1
  mem : p.2.1≤ low w t+1+10*allowance l.length
  gates : p.2.2.length≤10*allowance l.length
  valid : ∀ g∈p.2.2.reverse,g.Valid p.2.1 (low w t+1)
  out : ∀ i∈p.1,i< p.2.1
  olen : p.1.length=low w t
  act : ∀ a b j,a< N → j<2^t → ∀ i (h : i< p.1.length),
    evalRaw p.2.2.reverse (plain hi w t a b j) p.1[i]=plain hi w t (adjusted hi inv N (2^t) a j) b j i
lemma cert (hi inv : Bool) (w t N : ℕ) (l : Str) (hl : l.length=span w t) (hN : 0< N) (hn : N≤2^w) :
    Cert hi inv w t N l (build hi inv w t N (2^t) l) := by
  let z := low w t
  let p := run (params N (2^t)) l z (ops hi inv) (inputs hi w t l) (z+1,[])
  obtain ⟨hT,hW,hG,hI⟩ := spec_prog (ops hi inv) (params N (2^t)) l (st:=(z+1,[])) (Nat.lt_succ_self z)
    (input_ready hi w t l) (by rw [hl];exact op_ok hi inv w t N hN hn)
  change Available l.length p.2.1 p.1 at hT
  change p.2.1≤ z+1+10*allowance l.length at hW
  change p.2.2.length≤0+10*allowance l.length at hG
  obtain ⟨hF,gs,he,hvalid,hact⟩ := hI
  change z+1≤ p.2.1 at hF
  have hZ : z< p.2.1 := by omega
  have hgs : p.2.2.reverse=gs := by change p.2.2=gs.reverse++[] at he;simp [he]
  change Cert hi inv w t N l ((reg w t).map (fun i => loc hi w t i p.1),p.2)
  refine ⟨hF,hW,by dsimp only;omega,by simpa only [hgs] using hvalid,?_,by simp [reg],?_⟩
  · intro i hi';obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi'
    have hh : k< z := List.mem_range.mp hk
    unfold loc;split
    · exact lookup_lt hZ hT _ _
    · exact hh.trans hZ
  · intro a b j ha hj i hi'
    have hlow : i< z := by simpa [reg,z] using hi'
    let σ := plain hi w t a b j
    have hz : σ z=false := high_zero hi w t a b j _ le_rfl
    obtain ⟨hs,_,hv⟩ := hact σ (fun k hk => high_zero _ _ _ _ _ _ _ (by change z+1≤ k at hk;omega))
    have ht : p.1.map (bitsVal (evalRaw gs σ))=vals (params N (2^t)) l.length (ops hi inv) [a,j] := by
      simpa only [σ,input_val hi w t a b j l hl (ha.trans_le hn) hj] using hv hz
    have hz' : evalRaw gs σ z=false := (hs _ (Nat.lt_succ_self z)).trans hz
    simp only [List.getElem_map,reg,List.getElem_range,hgs,loc]
    split_ifs with hh
    · have hw : i-slot hi w< w := by omega
      have hk : i-slot hi w< l.length := by rw [hl];dsimp [span,low];omega
      have H := lookup_val _ hz' hT 11 _ hk
      rw [ht,hl,program_value hi inv w t N a j hn ha hj] at H
      rw [show plain hi w t (adjusted hi inv N (2^t) a j) b j i=(adjusted hi inv N (2^t) a j).testBit (i-slot hi w) by
        convert active hi w t (adjusted hi inv N (2^t) a j) b j (i-slot hi w) hw using 2 <;> omega]
      exact H
    · exact (hs i (by omega)).trans (inactive hi w t _ _ b j i hh)
end ClockArith
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicFrequency QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine
namespace ClockArith
lemma is_large (w t : ℕ) (l : Str) (hl : l.length=span w t) : top w t l+(reg w t).length≤ host w t := by
  simp only [top,reg,List.length_range,allowance,hl,span,low,host]
  nlinarith [Nat.zero_le (w*w),Nat.zero_le (w*t),Nat.zero_le (t*t)]
lemma net_valid (hi : Bool) (w t N : ℕ) (l : Str) (hl : l.length=span w t) (hN : 0< N) (hn : N≤2^w) :
    ∀ g∈net hi w t N (2^t) l,g.Valid (host w t) 0 := by
  have a := cert hi false w t N l hl hN hn
  have b := cert hi true w t N l hl hN hn
  have hsize : low w t+1≤ top w t l := by dsimp [top];omega
  have hv := valid_bennettCircuit (inWires:=reg w t) hsize
    (fun i hi => Nat.lt_succ_of_lt (List.mem_range.mp hi))
    (fun g hg => RGate.Valid_mono (a.valid g hg) a.mem le_rfl)
    (fun i hi => (a.out i hi).trans_le a.mem)
    (fun g hg => RGate.Valid_mono (b.valid g hg) b.mem le_rfl)
    (fun i hi => (b.out i hi).trans_le b.mem)
  intro g hg;exact RGate.Valid_mono (hv g hg) (is_large w t l hl) le_rfl
lemma net_action (hi : Bool) (w t N : ℕ) (l : Str) (hl : l.length=span w t) (hN : 0< N) (hn : N≤2^w)
    (a a' b j : ℕ) (ha : a< N) (ha' : a'< N) (hj : j<2^t)
    (hf : adjusted hi false N (2^t) a j=a') (hb : adjusted hi true N (2^t) a' j=a) :
    evalRaw (net hi w t N (2^t) l) (plain hi w t a b j)=plain hi w t a' b j := by
  let f := build hi false w t N (2^t) l
  let g := build hi true w t N (2^t) l
  let n := low w t
  let R := reg w t
  let old := plain hi w t a b j
  let new := plain hi w t a' b j
  have cf := cert hi false w t N l hl hN hn
  have cg := cert hi true w t N l hl hN hn
  have hsize : n+1≤ top w t l := by dsimp [n,top];omega
  have hlen : R.length=n := List.length_range
  have hr (k : ℕ) (hk : k< R.length) : R[k]=k := List.getElem_range hk
  let F := fun _ : ℕ → Bool => R.map new
  have Fl : ∀ σ,(F σ).length=R.length := by simp [F]
  have Fk (σ : ℕ → Bool) (k : ℕ) (hk : k<(F σ).length) : (F σ)[k]=new k := by simp [F,R,reg]
  let Good := fun σ : ℕ → Bool => ∀ i,i≤ n → σ i=old i
  have H := evalRaw_bennettCircuit Good hsize (inWires:=R) (outF:=f.1) (outFinv:=g.1)
    (gsF:=f.2.2.reverse) (gsFinv:=g.2.2.reverse)
    (fun i h => Nat.lt_succ_of_lt (List.mem_range.mp h)) List.nodup_range
    (fun g h => RGate.Valid_mono (cf.valid g h) cf.mem le_rfl)
    (fun i h => (cf.out i h).trans_le cf.mem) (cf.olen.trans hlen.symm)
    (fun g h => RGate.Valid_mono (cg.valid g h) cg.mem le_rfl)
    (fun i h => (cg.out i h).trans_le cg.mem) (cg.olen.trans hlen.symm)
    F Fl (fun σ hG hc k hk => by
      have he : σ=old := by
        funext i;by_cases h : i≤ n
        · exact hG i h
        · exact (hc i (by omega)).trans (high_zero hi w t a b j i (by change n≤ i;omega)).symm
      subst σ;rw [Fk old k _];simpa only [hf] using cf.act a b j ha hj k (by rw [cf.olen];simpa only [R,reg,List.length_range] using hk))
    (fun σ hc σ₀ hG _ hother hon k hk => by
      have he : σ=new := by
        funext i;by_cases h : i< n
        · have hh := hon i (hlen ▸ h);simpa only [hr,Fk] using hh
        · by_cases hh : i=n
          · subst i
            have hh := hother n (by omega) (by simp [R,reg,n])
            exact hh.trans ((hG n le_rfl).trans ((high_zero hi w t a b j n le_rfl).trans (high_zero hi w t a' b j n le_rfl).symm))
          · exact (hc i (by omega)).trans (high_zero hi w t a' b j i (by change n≤ i;omega)).symm
      subst σ;rw [hr,hG k (Nat.le_of_lt (hlen ▸ hk))]
      simpa only [hb] using cg.act a' b j ha' hj k (by rw [cg.olen];simpa only [R,reg,List.length_range] using hk))
    old (fun _ _ => rfl) (fun i h => high_zero _ _ _ _ _ _ _ (by change n≤ i;omega))
  change evalRaw (bennettCircuit R f.1 f.2.2.reverse g.1 g.2.2.reverse (top w t l)) old=new
  funext i
  by_cases h : i< n
  · simpa only [hr,Fk] using H.1 i (hlen ▸ h)
  · by_cases hh : i=n
    · subst i
      exact (H.2.1 n (by omega) (by simp [R,reg,n])).trans ((high_zero hi w t a b j n le_rfl).trans (high_zero hi w t a' b j n le_rfl).symm)
    · exact (H.2.2 i (by omega)).trans (high_zero hi w t a' b j i (by change n≤ i;omega)).symm
lemma physical (hi : Bool) (w t N : ℕ) [NeZero N] (hn : N≤2^w) (a b : ZMod N) (j : ZMod (order t)) :
    let a' := a-delta hi N (order t) j
    act (circUnitary (circuit hi w t N)) (ket (word w t N (if hi then b else a) (if hi then a else b) j))=
      ket (word w t N (if hi then b else a') (if hi then a' else b) j) := by
  let l := tape w t
  have hl : l.length=span w t := by simp [l,tape]
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  let a' := a-delta hi N (order t) j
  let old := word w t N (if hi then b else a) (if hi then a else b) j
  have he : extendQ old=plain hi w t a.val b.val j.val := by
    funext i;unfold extendQ;split
    next h => exact word_plain hi w t N a b j ⟨i,h⟩
    next h => exact (high_zero hi w t _ _ _ _ (by dsimp [low,host] at *;omega)).symm
  have H := net_action hi w t N l hl hN hn a.val a'.val b.val j.val (ZMod.val_lt a) (ZMod.val_lt a') (ZMod.val_lt j)
    (adjusted_mod hi false N (order t) a j) (by simpa only [a',if_true,sub_add_cancel,order] using adjusted_mod hi true N (order t) a' j)
  dsimp only
  unfold circuit;rw [act_compileRaw_ket _ (net_valid hi w t N l hl hN hn)]
  apply congrArg ket;funext i
  change evalRaw (net hi w t N (2^t) l) (extendQ old) i.val=_
  rw [he,H];exact (word_plain hi w t N a' b j i).symm
end ClockArith
end
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity
open SortToolbox SortToolbox.Engine
namespace ClockArith
lemma poly_size (hi : Bool) (w t N : ℕ) (hN : 0< N) (hn : N≤2^w) :
    (circuit hi w t N).length≤1000000*(w+t+1000000+1)^1000000 := by
  let l := tape w t;have hl : l.length=span w t := by simp [l,tape]
  let F := build hi false w t N (2^t) l;let G := build hi true w t N (2^t) l
  have a := cert hi false w t N l hl hN hn;have b := cert hi true w t N l hl hN hn
  have hF := a.gates;have hG := b.gates
  let R := reg w t
  have hr : R.length=low w t := List.length_range
  have hlen : (((List.range R.length).map (·+top w t l))).length=R.length := by simp
  have hs := swapPairGates_length (reg w t) _ hlen.symm
  change (swapPairsRaw (reg w t) ((List.range (reg w t).length).map (·+top w t l))).length=3*(reg w t).length at hs
  change (reg w t).length=low w t at hr
  rw [hr] at hs
  have raw_bound : (net hi w t N (2^t) l).length≤40*allowance l.length+5*low w t := by
    simp only [net,bennettCircuit,List.length_append,List.length_reverse,hs,List.length_zipWith,List.length_map,
      List.length_range,a.olen,b.olen,hr,min_self];omega
  have H := compileRaw_length_le (host w t) (net hi w t N (2^t) l)
  change (circuit hi w t N).length≤_ at H
  have hz : ccx3.length=24 := by decide
  rw [hz] at H
  let B := w+t+1000000+1
  have hp : B^2≤ B^1000000 := Nat.pow_le_pow_right (by dsimp [B];omega) (by decide)
  apply (show (circuit hi w t N).length≤1000000*B^2 from ?_).trans (Nat.mul_le_mul_left _ hp)
  rw [allowance,hl,span,low] at raw_bound
  dsimp [B];nlinarith [Nat.zero_le (w*w),Nat.zero_le (w*t),Nat.zero_le (t*t)]
end ClockArith
end

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity

theorem solution (hi : Bool) (w t N : ℕ) [NeZero N] (hn : N≤2^w) :
    (ClockArith.circuit hi w t N).length≤1000000*(w+t+1000000+1)^1000000 ∧
    ∀ a b : ZMod N,∀ j : ZMod (order t),
      let a' := a-(if hi then (j.val:ZMod N) else CyclicFrequency.readout N (order t) j)
      act (circUnitary (ClockArith.circuit hi w t N)) (ket (word w t N (if hi then b else a) (if hi then a else b) j))=
        ket (word w t N (if hi then b else a') (if hi then a' else b) j) := by
  exact ⟨ClockArith.poly_size hi w t N (Nat.pos_of_ne_zero (NeZero.ne N)) hn,ClockArith.physical hi w t N hn⟩
