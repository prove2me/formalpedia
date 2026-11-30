-- Prove2me | solution 1 for GL2QFT.Circuits.excOffer_shuffle_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T04:35:09.464397+00:00
-- url     : https://prove2.me/submissions/47461301-6ef3-49af-aff5-382be9095312

import Definitions.hex_ae.hex_c1.Def_GL2QFT_Circuits_ExceptionalShuffle
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_af.hex_25.Thm_GL2QFT_Circuits_excOffer_unrank

/-! Uniform, clean realization of the exceptional two-register permutation.
The word arithmetic engine and the circuit printer reuse the accepted
rfixSort_uniform construction, including dmitry's reversible arithmetic and
finite binary programs (Apache-2.0). The arithmetic below unpacks the
actual representation encoding at every input, including malformed lanes. -/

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

def tdg {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i, .s i, .t i]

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

def ccx3Mid : List (Instr 3) :=
  ([.h 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ tdg 2 ++
  ([.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ tdg 2 ++
  ([.cnot 0 2 (by decide), .t 2, .h 2] : List (Instr 3))

def ccx3 : List (Instr 3) :=
  ccx3Mid ++ ([.t 1, .cnot 0 1 (by decide), .t 0] : List (Instr 3)) ++ tdg 1 ++
  ([.cnot 0 1 (by decide)] : List (Instr 3))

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

def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n :=
  ⟨![i, j, k], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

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

abbrev RGate := ℕ × ℕ × ℕ × ℕ
abbrev BState := ℕ × List RGate

def rgX (i : ℕ) : RGate := (0, i, 0, 0)
def rgCnot (i j : ℕ) : RGate := (1, i, j, 0)
def rgCcx (i j k : ℕ) : RGate := (2, i, j, k)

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

def RGate.toInstr (n : ℕ) (g : RGate) : List (Instr n) :=
  if h0 : g.1 = 0 then
    if hi : g.2.1 < n then [.x ⟨g.2.1, hi⟩] else []
  else if h1 : g.1 = 1 then
    if hij : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.1 ≠ g.2.2.1 then
      [.cnot ⟨g.2.1, hij.1⟩ ⟨g.2.2.1, hij.2.1⟩ (fun h => hij.2.2 (congrArg Fin.val h))]
    else []
  else if h2 : g.1 = 2 then
    if hijk : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.2.2 < n ∧
        g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2 then
      mapCirc (wire3 ⟨g.2.1, hijk.1⟩ ⟨g.2.2.1, hijk.2.1⟩ ⟨g.2.2.2, hijk.2.2.1⟩
        (fun h => hijk.2.2.2.1 (congrArg Fin.val h))
        (fun h => hijk.2.2.2.2.1 (congrArg Fin.val h))
        (fun h => hijk.2.2.2.2.2 (congrArg Fin.val h))) ccx3
    else []
  else []

def compileRaw (n : ℕ) (gs : List RGate) : List (Instr n) :=
  gs.flatMap (RGate.toInstr n)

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

def natToBools (cap : List Bool) (n : ℕ) : List Bool :=
  (cap.foldl (fun (st : ℕ × List Bool) (_ : Bool) => (st.1 / 2, (st.1 % 2 = 1) :: st.2)) (n, [])).2.reverse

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

def constBit (b : Bool) (st : BState) : ℕ × BState :=
  (st.1, (st.1 + 1, if b then rgX st.1 :: st.2 else st.2))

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

def notBit (a : ℕ) (st : BState) : ℕ × BState :=
  (st.1, (st.1 + 1, rgX st.1 :: rgCnot a st.1 :: st.2))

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

def xorBit (a b : ℕ) (st : BState) : ℕ × BState :=
  (st.1, (st.1 + 1, rgCnot b st.1 :: rgCnot a st.1 :: st.2))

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

def andBit (a b : ℕ) (st : BState) : ℕ × BState :=
  if a = b then (st.1, (st.1 + 1, rgCnot a st.1 :: st.2))
  else (st.1, (st.1 + 1, rgCcx a b st.1 :: st.2))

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

def muxBit (sel a b : ℕ) (st : BState) : ℕ × BState :=
  let p1 := xorBit a b st
  let p2 := andBit sel p1.1 p1.2
  xorBit b p2.1 p2.2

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

def fullAdder (a b cin : ℕ) (st : BState) : (ℕ × ℕ) × BState :=
  let p1 := xorBit a b st
  let p2 := xorBit p1.1 cin p1.2
  let p3 := andBit a b p2.2
  let p4 := andBit p1.1 cin p3.2
  let p5 := xorBit p3.1 p4.1 p4.2
  ((p2.1, p5.1), p5.2)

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

def constBitsStep (acc : List ℕ × BState) (b : Bool) : List ℕ × BState :=
  let p := constBit b acc.2
  (p.1 :: acc.1, p.2)

def constBits (bs : List Bool) (st : BState) : List ℕ × BState :=
  let r := bs.foldl constBitsStep ([], st)
  (r.1.reverse, r.2)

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

def notBitsStep (acc : List ℕ × BState) (x : ℕ) : List ℕ × BState :=
  let p := notBit x acc.2
  (p.1 :: acc.1, p.2)

def notBits (xs : List ℕ) (st : BState) : List ℕ × BState :=
  let r := xs.foldl notBitsStep ([], st)
  (r.1.reverse, r.2)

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

def addBitsStep (acc : (List ℕ × List ℕ × ℕ) × BState) (x : ℕ) : (List ℕ × List ℕ × ℕ) × BState :=
  let y := acc.1.2.1.head?.getD 0
  let ys' := acc.1.2.1.drop 1
  let c := acc.1.2.2
  let p := fullAdder x y c acc.2
  ((p.1.1 :: acc.1.1, ys', p.1.2), p.2)

def addBitsAux (xs ys : List ℕ) (cin : ℕ) (st : BState) : (List ℕ × ℕ) × BState :=
  let r := xs.foldl addBitsStep (([], ys, cin), st)
  ((r.1.1.reverse, r.1.2.2), r.2)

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

def subLtBits (xs ys : List ℕ) (st : BState) : (List ℕ × ℕ) × BState :=
  let p1 := notBits ys st
  let p2 := constBit true p1.2
  let p3 := addBitsAux xs p1.1 p2.1 p2.2
  let p4 := notBit p3.1.2 p3.2
  ((p3.1.1, p4.1), p4.2)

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

def muxBitsStep (sel : ℕ) (acc : (List ℕ × List ℕ) × BState) (x : ℕ) : (List ℕ × List ℕ) × BState :=
  let y := acc.1.2.head?.getD 0
  let ys' := acc.1.2.drop 1
  let p := muxBit sel x y acc.2
  ((p.1 :: acc.1.1, ys'), p.2)

def muxBits (sel : ℕ) (xs ys : List ℕ) (st : BState) : List ℕ × BState :=
  let r := xs.foldl (muxBitsStep sel) (([], ys), st)
  (r.1.1.reverse, r.2)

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

def mulBitsStep (z0 : ℕ) (ysPad : List ℕ) (acc : List ℕ × BState) (x : ℕ) : List ℕ × BState :=
  let L := ysPad.length
  let shifted := z0 :: acc.1.take (L - 1)
  let added := addBitsAux shifted ysPad z0 acc.2
  muxBits x added.1.1 shifted added.2

def mulBits (xs ys : List ℕ) (st : BState) : List ℕ × BState :=
  if xs.isEmpty then
    let cz := constBit false st
    (List.replicate ys.length cz.1, cz.2)
  else
    let cz := constBit false st
    let z0 := cz.1
    let ysPad := ys ++ List.replicate xs.length z0
    let acc0 := List.replicate ysPad.length z0
    xs.reverse.foldl (mulBitsStep z0 ysPad) (acc0, cz.2)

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

def divModStep (z0 : ℕ) (nExt : List ℕ) (acc : (List ℕ × List ℕ) × BState) (b : ℕ) :
    (List ℕ × List ℕ) × BState :=
  let W := nExt.length - 1
  let remExt := b :: acc.1.2
  let sub := subLtBits remExt nExt acc.2
  let rem := muxBits sub.1.2 (remExt.take W) (sub.1.1.take W) sub.2
  let qbit := notBit sub.1.2 rem.2
  ((qbit.1 :: acc.1.1, rem.1), qbit.2)

def divModConstBits (aBits : List ℕ) (nBits : List Bool) (st : BState) : (List ℕ × List ℕ) × BState :=
  let cz := constBit false st
  let z0 := cz.1
  let nConst := constBits nBits cz.2
  let nExt := nConst.1 ++ [z0]
  let rem0 := List.replicate nBits.length z0
  aBits.reverse.foldl (divModStep z0 nExt) (([], rem0), nConst.2)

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

def swapPairGates (a b : ℕ) : List RGate :=
  [rgCnot a b, rgCnot b a, rgCnot a b]

def swapPairsRaw (xs ys : List ℕ) : List RGate :=
  (List.zipWith swapPairGates xs ys).flatten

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

def bennettCircuit (inWires gsF_out : List ℕ) (gsF : List RGate)
    (gsFinv_out : List ℕ) (gsFinv : List RGate) (M : ℕ) : List RGate :=
  let tmp := (List.range inWires.length).map (· + M)
  (gsF ++ List.zipWith rgCnot gsF_out tmp ++ gsF.reverse) ++
  swapPairsRaw inWires tmp ++
  (gsFinv ++ List.zipWith rgCnot gsFinv_out tmp ++ gsFinv.reverse)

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
section Part5_CircPoly
open Engine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Polynomial

private lemma foldl_with_ctx {α β S : Type*} (step : α → S → β → S) (a : α) (xs : List β) (s : S) :
    xs.foldl (step a) s = (xs.foldl (fun p b => (p.1, step p.1 p.2 b)) (a, s)).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; exact ih _

private lemma enc_list_nat_le (ls : List ℕ) (B : ℕ) (hB : ∀ x ∈ ls, x.bits.length ≤ B) :
    (encodeList Nat.bits ls).length ≤ ls.length * (2 * B + 1) :=
  EncodedList.length_bound Nat.bits ls B hB

private lemma enc_rgate_le (g : RGate) (B : ℕ)
    (h1 : g.1 ≤ 4) (h2 : g.2.1.bits.length ≤ B) (h3 : g.2.2.1.bits.length ≤ B) (h4 : g.2.2.2.bits.length ≤ B) :
    (enc g).length ≤ 5 * B + 10 := by
  have h4b : g.1.bits.length ≤ 3 := (NatBinary.length_mono h1).trans (by decide)
  change (encodePair Nat.bits (encodePair Nat.bits (encodePair Nat.bits Nat.bits)) g).length ≤ 5 * B + 10
  simp only [encodePair_length]
  omega

private lemma enc_list_nat_member_bits {ls : List ℕ} {x : ℕ} (hx : x ∈ ls) :
    x.bits.length ≤ (encodeList Nat.bits ls).length :=
  EncodedList.member_length Nat.bits ls x hx

private lemma enc_list_rgate_member {gs : List RGate} {g : RGate} (hg : g ∈ gs) :
    (enc g).length ≤ (encodeList (enc (α := RGate)) gs).length :=
  EncodedList.member_length (enc (α := RGate)) gs g hg

private lemma bits_len_le_self (n : ℕ) : n.bits.length ≤ n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · cases b <;> simp
      · have hbl := NatBinary.bit_length b n
        have h2n : n + 1 ≤ Nat.bit b n := by cases b <;> simp [Nat.bit] <;> omega
        omega

private lemma andBit_bound (a b : ℕ) (st : BState) (B : ℕ)
    (ha : a.bits.length ≤ B ∨ a < st.1) (hb : b.bits.length ≤ B ∨ b < st.1) :
    let r := andBit a b st
    r.2.1 = st.1 + 1 ∧ r.2.2.length = st.2.length + 1 ∧ r.1 = st.1 ∧
    ∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧ (g.2.1 < st.1 + 1 ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + 1 ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + 1 ∨ g.2.2.2.bits.length ≤ B)) := by
  have ha' : a < st.1 + 1 ∨ a.bits.length ≤ B := by rcases ha with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  have hb' : b < st.1 + 1 ∨ b.bits.length ≤ B := by rcases hb with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  dsimp only [andBit]
  split_ifs with h
  · simp only [rgCnot]
    refine ⟨by simp, by simp, by simp, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg0
    · exact Or.inr ⟨by norm_num, ha', Or.inl (by simp only; omega), Or.inl (by simp only; omega)⟩
    · exact Or.inl hg0
  · simp only [rgCcx]
    refine ⟨by simp, by simp, by simp, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg0
    · exact Or.inr ⟨by norm_num, ha', hb', Or.inl (by simp only; omega)⟩
    · exact Or.inl hg0

private lemma muxBit_bound (sel a b : ℕ) (st : BState) (B : ℕ)
    (hs : sel.bits.length ≤ B ∨ sel < st.1) (ha : a.bits.length ≤ B ∨ a < st.1) (hb : b.bits.length ≤ B ∨ b < st.1) :
    let r := muxBit sel a b st
    r.2.1 = st.1 + 3 ∧ r.2.2.length = st.2.length + 5 ∧ r.1 = st.1 + 2 ∧
    ∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧ (g.2.1 < st.1 + 3 ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + 3 ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + 3 ∨ g.2.2.2.bits.length ≤ B)) := by
  have hs' : sel < st.1 + 3 ∨ sel.bits.length ≤ B := by rcases hs with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  have ha' : a < st.1 + 3 ∨ a.bits.length ≤ B := by rcases ha with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  have hb' : b < st.1 + 3 ∨ b.bits.length ≤ B := by rcases hb with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  dsimp only [muxBit]
  set x1 := xorBit a b st
  have hx1_1 : x1.1 = st.1 := rfl
  have hx1_s : x1.2.1 = st.1 + 1 := rfl
  have hx1_g : x1.2.2 = rgCnot b st.1 :: rgCnot a st.1 :: st.2 := rfl
  have hand := andBit_bound sel x1.1 x1.2 B
    (by rcases hs with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
    (Or.inr (by rw [hx1_1, hx1_s]; omega))
  dsimp only at hand
  set x2 := andBit sel x1.1 x1.2
  have hx2_1 : x2.1 = st.1 + 1 := by rw [hand.2.2.1, hx1_s]
  have hx2_s : x2.2.1 = st.1 + 2 := by rw [hand.1, hx1_s]
  have hx2_len : x2.2.2.length = st.2.length + 3 := by rw [hand.2.1, hx1_g]; simp
  set x3 := xorBit b x2.1 x2.2
  refine ⟨by simp [x3, xorBit, hx2_s], by simp [x3, xorBit, hx2_len], by simp [x3, xorBit, hx2_s], fun g hg => ?_⟩
  simp only [x3, xorBit, rgCnot] at hg
  rcases List.mem_cons.mp hg with rfl | hg1
  · exact Or.inr ⟨by simp only; norm_num, Or.inl (by simp only; rw [hx2_1]; omega), Or.inl (by simp only; rw [hx2_s]; omega), Or.inl (by simp only; omega)⟩
  · rcases List.mem_cons.mp hg1 with rfl | hg2
    · exact Or.inr ⟨by simp only; norm_num, hb', Or.inl (by simp only; rw [hx2_s]; omega), Or.inl (by simp only; omega)⟩
    · rcases hand.2.2.2 g hg2 with hg3 | ⟨g1, g2, g3, g4⟩
      · rw [hx1_g] at hg3
        rcases List.mem_cons.mp hg3 with rfl | hg4
        · exact Or.inr ⟨by norm_num [rgCnot], hb', Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
        · rcases List.mem_cons.mp hg4 with rfl | hg5
          · exact Or.inr ⟨by norm_num [rgCnot], ha', Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
          · exact Or.inl hg5
      · exact Or.inr ⟨g1,
          by rcases g2 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
          by rcases g3 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
          by rcases g4 with h | h <;> [exact Or.inl (by omega); exact Or.inr h]⟩

private lemma fullAdder_bound (a b cin : ℕ) (st : BState) (B : ℕ)
    (ha : a.bits.length ≤ B ∨ a < st.1) (hb : b.bits.length ≤ B ∨ b < st.1) (hc : cin.bits.length ≤ B ∨ cin < st.1) :
    let r := fullAdder a b cin st
    r.2.1 = st.1 + 5 ∧ r.2.2.length = st.2.length + 8 ∧
    st.1 ≤ r.1.1 ∧ r.1.1 < st.1 + 5 ∧ st.1 ≤ r.1.2 ∧ r.1.2 < st.1 + 5 ∧
    ∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧ (g.2.1 < st.1 + 5 ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + 5 ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + 5 ∨ g.2.2.2.bits.length ≤ B)) := by
  have ha' : a < st.1 + 5 ∨ a.bits.length ≤ B := by rcases ha with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  have hb' : b < st.1 + 5 ∨ b.bits.length ≤ B := by rcases hb with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  have hc' : cin < st.1 + 5 ∨ cin.bits.length ≤ B := by rcases hc with h | h <;> [exact Or.inr h; exact Or.inl (by omega)]
  dsimp only [fullAdder]
  set p1 := xorBit a b st
  set p2 := xorBit p1.1 cin p1.2
  have hp1_1 : p1.1 = st.1 := rfl
  have hp1_s : p1.2.1 = st.1 + 1 := rfl
  have hp2_1 : p2.1 = st.1 + 1 := rfl
  have hp2_s : p2.2.1 = st.1 + 2 := rfl
  have ha3 := andBit_bound a b p2.2 B
    (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
    (by rcases hb with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
  dsimp only at ha3
  set p3 := andBit a b p2.2
  have hp3_1 : p3.1 = st.1 + 2 := by rw [ha3.2.2.1, hp2_s]
  have hp3_s : p3.2.1 = st.1 + 3 := by rw [ha3.1, hp2_s]
  have ha4 := andBit_bound p1.1 cin p3.2 B
    (Or.inr (by rw [hp1_1, hp3_s]; omega))
    (by rcases hc with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
  dsimp only at ha4
  set p4 := andBit p1.1 cin p3.2
  have hp4_1 : p4.1 = st.1 + 3 := by rw [ha4.2.2.1, hp3_s]
  have hp4_s : p4.2.1 = st.1 + 4 := by rw [ha4.1, hp3_s]
  set p5 := xorBit p3.1 p4.1 p4.2
  have hp2_g : p2.2.2 = rgCnot cin (st.1 + 1) :: rgCnot st.1 (st.1 + 1) :: rgCnot b st.1 :: rgCnot a st.1 :: st.2 := rfl
  refine ⟨by simp [p5, xorBit, hp4_s], by simp [p5, xorBit, ha4.2.1, ha3.2.1, hp2_g],
    by simp [hp2_1], by simp [hp2_1], by simp [p5, xorBit, hp4_s], by simp [p5, xorBit, hp4_s], fun g hg => ?_⟩
  simp only [p5, xorBit, rgCnot] at hg
  rcases List.mem_cons.mp hg with rfl | hg1
  · exact Or.inr ⟨by simp only; norm_num, Or.inl (by simp only; rw [hp4_1]; omega), Or.inl (by simp only; rw [hp4_s]; omega), Or.inl (by simp only; omega)⟩
  · rcases List.mem_cons.mp hg1 with rfl | hg2
    · exact Or.inr ⟨by simp only; norm_num, Or.inl (by simp only; rw [hp3_1]; omega), Or.inl (by simp only; rw [hp4_s]; omega), Or.inl (by simp only; omega)⟩
    · rcases ha4.2.2.2 g hg2 with hg3 | ⟨g1, g2, g3, g4⟩
      · rcases ha3.2.2.2 g hg3 with hg4 | ⟨g1, g2, g3, g4⟩
        · rw [hp2_g] at hg4
          rcases List.mem_cons.mp hg4 with rfl | hg5
          · exact Or.inr ⟨by norm_num [rgCnot], hc', Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
          · rcases List.mem_cons.mp hg5 with rfl | hg6
            · exact Or.inr ⟨by norm_num [rgCnot], Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
            · rcases List.mem_cons.mp hg6 with rfl | hg7
              · exact Or.inr ⟨by norm_num [rgCnot], hb', Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
              · rcases List.mem_cons.mp hg7 with rfl | hg8
                · exact Or.inr ⟨by norm_num [rgCnot], ha', Or.inl (by simp only [rgCnot]; omega), Or.inl (by simp only [rgCnot]; omega)⟩
                · exact Or.inl hg8
        · exact Or.inr ⟨g1,
            by rcases g2 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
            by rcases g3 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
            by rcases g4 with h | h <;> [exact Or.inl (by omega); exact Or.inr h]⟩
      · exact Or.inr ⟨g1,
          by rcases g2 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
          by rcases g3 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
          by rcases g4 with h | h <;> [exact Or.inl (by omega); exact Or.inr h]⟩

@[fun_prop] theorem rgX_poly : Poly rgX := by unfold rgX; fun_prop
@[fun_prop] theorem rgX_poly_comp {α : Type} [Coding α] {i : α → ℕ} (hi : Poly i) :
    Poly (fun x => rgX (i x)) := Poly.comp (f := rgX) rgX_poly hi

@[fun_prop] theorem rgCnot_poly : Poly (fun x : ℕ × ℕ => rgCnot x.1 x.2) := by unfold rgCnot; fun_prop
@[fun_prop] theorem rgCnot_poly_comp {α : Type} [Coding α] {i j : α → ℕ} (hi : Poly i) (hj : Poly j) :
    Poly (fun x => rgCnot (i x) (j x)) :=
  Poly.comp (f := fun x : ℕ × ℕ => rgCnot x.1 x.2) rgCnot_poly (Poly.pair hi hj)

@[fun_prop] theorem rgCcx_poly : Poly (fun x : ℕ × (ℕ × ℕ) => rgCcx x.1 x.2.1 x.2.2) := by unfold rgCcx; fun_prop
@[fun_prop] theorem rgCcx_poly_comp {α : Type} [Coding α] {i j k : α → ℕ}
    (hi : Poly i) (hj : Poly j) (hk : Poly k) :
    Poly (fun x => rgCcx (i x) (j x) (k x)) :=
  Poly.comp (f := fun x : ℕ × (ℕ × ℕ) => rgCcx x.1 x.2.1 x.2.2) rgCcx_poly (Poly.pair hi (Poly.pair hj hk))

@[fun_prop] theorem constBit_poly : Poly (fun x : Bool × BState => constBit x.1 x.2) := by
  unfold constBit; fun_prop
@[fun_prop] theorem constBit_poly_comp {α : Type} [Coding α] {b : α → Bool} {st : α → BState}
    (hb : Poly b) (hst : Poly st) : Poly (fun x => constBit (b x) (st x)) :=
  Poly.comp (f := fun x : Bool × BState => constBit x.1 x.2) constBit_poly (Poly.pair hb hst)

@[fun_prop] theorem notBit_poly : Poly (fun x : ℕ × BState => notBit x.1 x.2) := by
  unfold notBit; fun_prop
@[fun_prop] theorem notBit_poly_comp {α : Type} [Coding α] {a : α → ℕ} {st : α → BState}
    (ha : Poly a) (hst : Poly st) : Poly (fun x => notBit (a x) (st x)) :=
  Poly.comp (f := fun x : ℕ × BState => notBit x.1 x.2) notBit_poly (Poly.pair ha hst)

@[fun_prop] theorem xorBit_poly : Poly (fun x : ℕ × (ℕ × BState) => xorBit x.1 x.2.1 x.2.2) := by
  unfold xorBit; fun_prop
@[fun_prop] theorem xorBit_poly_comp {α : Type} [Coding α] {a b : α → ℕ} {st : α → BState}
    (ha : Poly a) (hb : Poly b) (hst : Poly st) : Poly (fun x => xorBit (a x) (b x) (st x)) :=
  Poly.comp (f := fun x : ℕ × (ℕ × BState) => xorBit x.1 x.2.1 x.2.2) xorBit_poly (Poly.pair ha (Poly.pair hb hst))

@[fun_prop] theorem andBit_poly : Poly (fun x : ℕ × (ℕ × BState) => andBit x.1 x.2.1 x.2.2) := by
  unfold andBit; fun_prop
@[fun_prop] theorem andBit_poly_comp {α : Type} [Coding α] {a b : α → ℕ} {st : α → BState}
    (ha : Poly a) (hb : Poly b) (hst : Poly st) : Poly (fun x => andBit (a x) (b x) (st x)) :=
  Poly.comp (f := fun x : ℕ × (ℕ × BState) => andBit x.1 x.2.1 x.2.2) andBit_poly (Poly.pair ha (Poly.pair hb hst))

@[fun_prop] theorem muxBit_poly : Poly (fun x : ℕ × (ℕ × (ℕ × BState)) => muxBit x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold muxBit; fun_prop
@[fun_prop] theorem muxBit_poly_comp {α : Type} [Coding α] {sel a b : α → ℕ} {st : α → BState}
    (hs : Poly sel) (ha : Poly a) (hb : Poly b) (hst : Poly st) :
    Poly (fun x => muxBit (sel x) (a x) (b x) (st x)) :=
  Poly.comp (f := fun x : ℕ × (ℕ × (ℕ × BState)) => muxBit x.1 x.2.1 x.2.2.1 x.2.2.2)
    muxBit_poly (Poly.pair hs (Poly.pair ha (Poly.pair hb hst)))

@[fun_prop] theorem fullAdder_poly :
    Poly (fun x : ℕ × (ℕ × (ℕ × BState)) => fullAdder x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold fullAdder; fun_prop
@[fun_prop] theorem fullAdder_poly_comp {α : Type} [Coding α] {a b cin : α → ℕ} {st : α → BState}
    (ha : Poly a) (hb : Poly b) (hc : Poly cin) (hst : Poly st) :
    Poly (fun x => fullAdder (a x) (b x) (cin x) (st x)) :=
  Poly.comp (f := fun x : ℕ × (ℕ × (ℕ × BState)) => fullAdder x.1 x.2.1 x.2.2.1 x.2.2.2)
    fullAdder_poly (Poly.pair ha (Poly.pair hb (Poly.pair hc hst)))

@[fun_prop] theorem constBitsStep_poly :
    Poly (fun x : (List ℕ × BState) × Bool => constBitsStep x.1 x.2) := by
  unfold constBitsStep; fun_prop

noncomputable def constBitsFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := List ℕ × BState)))
      (enc (α := List ℕ × BState))
      (fun x : List Bool × (List ℕ × BState) => x.1.foldl constBitsStep x.2) := by
  refine PolyProgram.listFold constBitsStep_poly.program false (50 * X ^ 2 + 200 * X + 50) (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le encodeBool as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have hacc_len : (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate)))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have ha1_enc : (encodeList Nat.bits acc.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha2_enc : (encodeList (enc (α := RGate)) acc.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hinv : ∀ (ls : List Bool) (a : List ℕ × BState),
      let r := ls.foldl constBitsStep a
      r.2.1 = a.2.1 + ls.length ∧
      r.1.length ≤ a.1.length + ls.length ∧
      r.2.2.length ≤ a.2.2.length + ls.length ∧
      (∀ w ∈ r.1, w ∈ a.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨ (g.1 ≤ 4 ∧ g.2.1 < a.2.1 + ls.length ∧ g.2.2.1 = 0 ∧ g.2.2.2 = 0)) := by
    intro ls
    induction ls with
    | nil => intro a; exact ⟨rfl, le_rfl, le_rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons b ls ih =>
        intro a
        simp only [List.foldl_cons, List.length_cons]
        have hstep : (constBitsStep a b).2.1 = a.2.1 + 1 ∧
            (constBitsStep a b).1.length ≤ a.1.length + 1 ∧
            (constBitsStep a b).2.2.length ≤ a.2.2.length + 1 ∧
            (∀ w ∈ (constBitsStep a b).1, w ∈ a.1 ∨ w = a.2.1) ∧
            (∀ g ∈ (constBitsStep a b).2.2, g ∈ a.2.2 ∨ (g.1 ≤ 4 ∧ g.2.1 = a.2.1 ∧ g.2.2.1 = 0 ∧ g.2.2.2 = 0)) := by
          cases b
          · simp only [constBitsStep, constBit, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simp, by simp, Nat.le_succ _, fun w hw => ?_, fun g hg => Or.inl hg⟩
            rcases List.mem_cons.mp hw with rfl | hw <;> [exact Or.inr rfl; exact Or.inl hw]
          · simp only [constBitsStep, constBit, ↓reduceIte, rgX]
            refine ⟨by simp, by simp, by simp, fun w hw => ?_, fun g hg => ?_⟩
            · rcases List.mem_cons.mp hw with rfl | hw <;> [exact Or.inr rfl; exact Or.inl hw]
            · rcases List.mem_cons.mp hg with rfl | hg <;> [exact Or.inr ⟨by norm_num, rfl, rfl, rfl⟩; exact Or.inl hg]
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih (constBitsStep a b)
        refine ⟨by omega, by omega, by omega, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases hstep.2.2.2.1 w hw1 with ha | rfl
            · exact Or.inl ha
            · exact Or.inr ⟨le_rfl, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
        · rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hstep.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1, by omega, h3, h4⟩
          · exact Or.inr ⟨g1, by omega, g3, g4⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := hinv pre acc
  set res := pre.foldl constBitsStep acc
  have hs0_bits : acc.2.1.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have hmax_bits : ∀ w, w < acc.2.1 + pre.length → w.bits.length ≤ L + 1 := fun w hw => by
    have := NatBinary.length_mono hw.le
    exact this.trans ((NatBinary.add_length acc.2.1 pre.length).trans (by omega))
  have ha1_len : acc.1.length ≤ L := (EncodedList.length_le Nat.bits acc.1).trans ha1_enc
  have ha2_len : acc.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2).trans ha2_enc
  have hr1_enc : (encodeList Nat.bits res.1).length ≤ (2 * L) * (2 * (L + 1) + 1) := by
    refine (enc_list_nat_le res.1 (L + 1) (fun w hw => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rcases r4 w hw with hw1 | ⟨_, hw2⟩
    · exact (enc_list_nat_member_bits hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hrg_len : ∀ g ∈ res.2.2, (enc g).length ≤ 5 * (L + 1) + 10 := fun g hg => by
    rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · refine enc_rgate_le g (L + 1) g1 (hmax_bits g.2.1 g2) (by simp [g3]) (by simp [g4])
  have hr2_enc : (encodeList (enc (α := RGate)) res.2.2).length ≤ (2 * L) * (2 * (5 * (L + 1) + 10) + 1) :=
    (EncodedList.length_bound (enc (α := RGate)) res.2.2 (5 * (L + 1) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hr21_bits : res.2.1.bits.length ≤ L + 1 := by
    rw [r1]; exact (NatBinary.add_length acc.2.1 pre.length).trans (by omega)
  change (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate)))) res).length ≤
      (50 * X ^ 2 + 200 * X + 50).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

@[fun_prop] theorem constBitsFold_poly :
    Poly (fun x : List Bool × (List ℕ × BState) => x.1.foldl constBitsStep x.2) :=
  ⟨constBitsFoldProg⟩

@[fun_prop] theorem constBitsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → List ℕ × BState}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl constBitsStep (init x)) :=
  Poly.comp (f := fun p : List Bool × (List ℕ × BState) => p.1.foldl constBitsStep p.2)
    constBitsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem constBits_poly :
    Poly (fun x : List Bool × BState => constBits x.1 x.2) := by
  unfold constBits; fun_prop
@[fun_prop] theorem constBits_poly_comp {α : Type} [Coding α] {bs : α → List Bool} {st : α → BState}
    (hbs : Poly bs) (hst : Poly st) : Poly (fun x => constBits (bs x) (st x)) :=
  Poly.comp (f := fun p : List Bool × BState => constBits p.1 p.2) constBits_poly (Poly.pair hbs hst)

@[fun_prop] theorem notBitsStep_poly :
    Poly (fun x : (List ℕ × BState) × ℕ => notBitsStep x.1 x.2) := by
  unfold notBitsStep; fun_prop

noncomputable def notBitsFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := List ℕ × BState)))
      (enc (α := List ℕ × BState))
      (fun x : List ℕ × (List ℕ × BState) => x.1.foldl notBitsStep x.2) := by
  refine PolyProgram.listFold notBitsStep_poly.program 0 (50 * X ^ 2 + 200 * X + 50) (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le Nat.bits as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have has_bits : ∀ x ∈ pre, x.bits.length ≤ L := fun x hx => by
    have hmem : x ∈ as := by rw [he]; exact List.mem_append.mpr (Or.inl hx)
    exact (enc_list_nat_member_bits hmem).trans (by simp [L, enc, Coding.encode, encodePair_length]; omega)
  have hacc_len : (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate)))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have ha1_enc : (encodeList Nat.bits acc.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha2_enc : (encodeList (enc (α := RGate)) acc.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hinv : ∀ (ls : List ℕ) (a : List ℕ × BState),
      (∀ x ∈ ls, x.bits.length ≤ L) →
      let r := ls.foldl notBitsStep a
      r.2.1 = a.2.1 + ls.length ∧
      r.1.length ≤ a.1.length + ls.length ∧
      r.2.2.length ≤ a.2.2.length + 2 * ls.length ∧
      (∀ w ∈ r.1, w ∈ a.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧ (g.2.1 < a.2.1 + ls.length ∨ g.2.1.bits.length ≤ L) ∧
         g.2.2.1 < a.2.1 + ls.length ∧ g.2.2.2 = 0)) := by
    intro ls
    induction ls with
    | nil => intro a _; exact ⟨rfl, le_rfl, le_rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hls
        simp only [List.foldl_cons, List.length_cons]
        have hx : x.bits.length ≤ L := hls x List.mem_cons_self
        have hstep : (notBitsStep a x).2.1 = a.2.1 + 1 ∧
            (notBitsStep a x).1.length ≤ a.1.length + 1 ∧
            (notBitsStep a x).2.2.length ≤ a.2.2.length + 2 ∧
            (∀ w ∈ (notBitsStep a x).1, w ∈ a.1 ∨ w = a.2.1) ∧
            (∀ g ∈ (notBitsStep a x).2.2, g ∈ a.2.2 ∨
              (g.1 ≤ 4 ∧ (g.2.1 < a.2.1 + 1 ∨ g.2.1.bits.length ≤ L) ∧
               g.2.2.1 < a.2.1 + 1 ∧ g.2.2.2 = 0)) := by
          simp only [notBitsStep, notBit, rgX, rgCnot]
          refine ⟨by simp, by simp, by simp, fun w hw => ?_, fun g hg => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hw' <;> [exact Or.inr rfl; exact Or.inl hw']
          · rcases List.mem_cons.mp hg with rfl | hg1
            · exact Or.inr ⟨by norm_num, Or.inl (by simp only; omega), by simp only; omega, rfl⟩
            · rcases List.mem_cons.mp hg1 with rfl | hg2
              · exact Or.inr ⟨by norm_num, Or.inr hx, by simp only; omega, rfl⟩
              · exact Or.inl hg2
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih (notBitsStep a x) (fun y hy => hls y (List.mem_cons_of_mem _ hy))
        refine ⟨by omega, by omega, by omega, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases hstep.2.2.2.1 w hw1 with ha | rfl
            · exact Or.inl ha
            · exact Or.inr ⟨le_rfl, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
        · rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hstep.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1, by rcases h2 with h2 | h2 <;> [exact Or.inl (by omega); exact Or.inr h2], by omega, h4⟩
          · exact Or.inr ⟨g1, by rcases g2 with g2 | g2 <;> [exact Or.inl (by omega); exact Or.inr g2], by omega, g4⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := hinv pre acc has_bits
  set res := pre.foldl notBitsStep acc
  have ha1_enc : (encodeList Nat.bits acc.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha2_enc : (encodeList (enc (α := RGate)) acc.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hs0_bits : acc.2.1.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have hmax_bits : ∀ w, w < acc.2.1 + pre.length → w.bits.length ≤ L + 1 := fun w hw =>
    (NatBinary.length_mono hw.le).trans ((NatBinary.add_length acc.2.1 pre.length).trans (by omega))
  have ha1_len : acc.1.length ≤ L := (EncodedList.length_le Nat.bits acc.1).trans ha1_enc
  have ha2_len : acc.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2).trans ha2_enc
  have hr1_enc : (encodeList Nat.bits res.1).length ≤ (2 * L) * (2 * (L + 1) + 1) := by
    refine (enc_list_nat_le res.1 (L + 1) (fun w hw => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rcases r4 w hw with hw1 | ⟨_, hw2⟩
    · exact (enc_list_nat_member_bits hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hrg_len : ∀ g ∈ res.2.2, (enc g).length ≤ 5 * (L + 1) + 10 := fun g hg => by
    rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · have hg2 : g.2.1.bits.length ≤ L + 1 := by
        rcases g2 with h | h <;> [exact hmax_bits _ h; omega]
      exact enc_rgate_le g (L + 1) g1 hg2 (hmax_bits _ g3) (by simp [g4])
  have hr2_enc : (encodeList (enc (α := RGate)) res.2.2).length ≤ (3 * L) * (2 * (5 * (L + 1) + 10) + 1) :=
    (EncodedList.length_bound (enc (α := RGate)) res.2.2 (5 * (L + 1) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hr21_bits : res.2.1.bits.length ≤ L + 1 := by
    rw [r1]; exact (NatBinary.add_length acc.2.1 pre.length).trans (by omega)
  change (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate)))) res).length ≤
      (50 * X ^ 2 + 200 * X + 50).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

@[fun_prop] theorem notBitsFold_poly :
    Poly (fun x : List ℕ × (List ℕ × BState) => x.1.foldl notBitsStep x.2) :=
  ⟨notBitsFoldProg⟩

@[fun_prop] theorem notBitsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → List ℕ × BState}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl notBitsStep (init x)) :=
  Poly.comp (f := fun p : List ℕ × (List ℕ × BState) => p.1.foldl notBitsStep p.2)
    notBitsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem notBits_poly :
    Poly (fun x : List ℕ × BState => notBits x.1 x.2) := by
  unfold notBits; fun_prop
@[fun_prop] theorem notBits_poly_comp {α : Type} [Coding α] {xs : α → List ℕ} {st : α → BState}
    (hxs : Poly xs) (hst : Poly st) : Poly (fun x => notBits (xs x) (st x)) :=
  Poly.comp (f := fun p : List ℕ × BState => notBits p.1 p.2) notBits_poly (Poly.pair hxs hst)

@[fun_prop] theorem addBitsStep_poly :
    Poly (fun x : ((List ℕ × List ℕ × ℕ) × BState) × ℕ => addBitsStep x.1 x.2) := by
  simp only [addBitsStep, List.drop_one]; fun_prop

noncomputable def addBitsFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := (List ℕ × List ℕ × ℕ) × BState)))
      (enc (α := (List ℕ × List ℕ × ℕ) × BState))
      (fun x : List ℕ × ((List ℕ × List ℕ × ℕ) × BState) => x.1.foldl addBitsStep x.2) := by
  refine PolyProgram.listFold addBitsStep_poly.program 0 (200 * X ^ 2 + 800 * X + 100) (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le Nat.bits as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have has_bits : ∀ x ∈ pre, x.bits.length ≤ L := fun x hx => by
    have hmem : x ∈ as := by rw [he]; exact List.mem_append.mpr (Or.inl hx)
    exact (enc_list_nat_member_bits hmem).trans (by simp [L, enc, Coding.encode, encodePair_length]; omega)
  have hacc_len : (encodePair (encodePair (encodeList Nat.bits) (encodePair (encodeList Nat.bits) Nat.bits))
      (encodePair Nat.bits (encodeList (enc (α := RGate)))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have ha11_enc : (encodeList Nat.bits acc.1.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha12_enc : (encodeList Nat.bits acc.1.2.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha22_enc : (encodeList (enc (α := RGate)) acc.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hs0_bits : acc.2.1.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hc0_bits : acc.1.2.2.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hy0_bits : ∀ y ∈ acc.1.2.1, y.bits.length ≤ L := fun y hy =>
    (enc_list_nat_member_bits hy).trans ha12_enc
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have h5_bits : (5 * pre.length).bits.length ≤ L + 3 := by
    have hm := NatBinary.mul_length 5 pre.length
    have h5 : (5 : ℕ).bits.length = 3 := rfl
    omega
  have hmax_bits : ∀ w, w < acc.2.1 + 5 * pre.length → w.bits.length ≤ L + 4 := fun w hw =>
    (NatBinary.length_mono hw.le).trans ((NatBinary.add_length acc.2.1 (5 * pre.length)).trans (by omega))
  have hinv : ∀ (ls : List ℕ) (a : (List ℕ × List ℕ × ℕ) × BState),
      (∀ x ∈ ls, x.bits.length ≤ L) →
      (∀ y ∈ a.1.2.1, y.bits.length ≤ L) →
      a.1.2.2.bits.length ≤ L ∨ a.1.2.2 < a.2.1 →
      let r := ls.foldl addBitsStep a
      r.2.1 ≤ a.2.1 + 5 * ls.length ∧
      r.1.1.length ≤ a.1.1.length + ls.length ∧
      r.1.2.1.length ≤ a.1.2.1.length ∧
      r.2.2.length ≤ a.2.2.length + 8 * ls.length ∧
      (∀ y ∈ r.1.2.1, y ∈ a.1.2.1) ∧
      (r.1.2.2 = a.1.2.2 ∨ (a.2.1 ≤ r.1.2.2 ∧ r.1.2.2 < a.2.1 + 5 * ls.length)) ∧
      (∀ w ∈ r.1.1, w ∈ a.1.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 5 * ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.1 + 5 * ls.length ∨ g.2.1.bits.length ≤ L) ∧
         (g.2.2.1 < a.2.1 + 5 * ls.length ∨ g.2.2.1.bits.length ≤ L) ∧
         (g.2.2.2 < a.2.1 + 5 * ls.length ∨ g.2.2.2.bits.length ≤ L))) := by
    intro ls
    induction ls with
    | nil =>
        intro a _ _ _
        simp only [List.foldl_nil, List.length_nil]
        exact ⟨by omega, le_rfl, le_rfl, le_rfl, fun _ h => h, Or.inl trivial, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hls hay hacin
        simp only [List.foldl_cons, List.length_cons]
        have hx : x.bits.length ≤ L := hls x List.mem_cons_self
        have hy_bits : (a.1.2.1.head?.getD 0).bits.length ≤ L := by
          cases hys : a.1.2.1 with
          | nil => simp
          | cons y ys => exact hay y (hys ▸ List.mem_cons_self)
        have hfa := fullAdder_bound x (a.1.2.1.head?.getD 0) a.1.2.2 a.2 L (Or.inl hx) (Or.inl hy_bits) hacin
        dsimp only at hfa
        have hstep : (addBitsStep a x).2.1 ≤ a.2.1 + 5 ∧
            (addBitsStep a x).1.1.length ≤ a.1.1.length + 1 ∧
            (addBitsStep a x).1.2.1.length ≤ a.1.2.1.length ∧
            (addBitsStep a x).2.2.length ≤ a.2.2.length + 8 ∧
            (∀ y ∈ (addBitsStep a x).1.2.1, y ∈ a.1.2.1) ∧
            ((addBitsStep a x).1.2.2 = a.1.2.2 ∨ (a.2.1 ≤ (addBitsStep a x).1.2.2 ∧ (addBitsStep a x).1.2.2 < a.2.1 + 5)) ∧
            (∀ w ∈ (addBitsStep a x).1.1, w ∈ a.1.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 5)) ∧
            (∀ g ∈ (addBitsStep a x).2.2, g ∈ a.2.2 ∨
              (g.1 ≤ 4 ∧
               (g.2.1 < a.2.1 + 5 ∨ g.2.1.bits.length ≤ L) ∧
               (g.2.2.1 < a.2.1 + 5 ∨ g.2.2.1.bits.length ≤ L) ∧
               (g.2.2.2 < a.2.1 + 5 ∨ g.2.2.2.bits.length ≤ L))) := by
          dsimp only [addBitsStep]
          refine ⟨hfa.1.le, by simp, by simp [List.length_drop], hfa.2.1.le,
            fun y hy => List.mem_of_mem_drop hy,
            Or.inr ⟨hfa.2.2.2.2.1, hfa.2.2.2.2.2.1⟩, fun w hw => ?_, hfa.2.2.2.2.2.2⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Or.inr ⟨hfa.2.2.1, hfa.2.2.2.1⟩
          · exact Or.inl hw'
        have hay' : ∀ y ∈ (addBitsStep a x).1.2.1, y.bits.length ≤ L := fun y hy => hay y (hstep.2.2.2.2.1 y hy)
        have hacin' : (addBitsStep a x).1.2.2.bits.length ≤ L ∨ (addBitsStep a x).1.2.2 < (addBitsStep a x).2.1 := by
          rcases hstep.2.2.2.2.2.1 with heq | ⟨_, hlt⟩
          · rw [heq]; rcases hacin with h | h
            · exact Or.inl h
            · right; exact lt_of_lt_of_le h (by dsimp only [addBitsStep]; omega)
          · right; exact lt_of_lt_of_le hlt (by dsimp only [addBitsStep]; omega)
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
          ih (addBitsStep a x) (fun z hz => hls z (List.mem_cons_of_mem _ hz)) hay' hacin'
        have ha_mono : a.2.1 ≤ (addBitsStep a x).2.1 := by dsimp only [addBitsStep]; omega
        refine ⟨by omega, by omega, by omega, by omega,
          fun y hy => hstep.2.2.2.2.1 y (r5 y hy), ?_, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r6 with heq | ⟨ha1, ha2⟩
          · rw [heq]; rcases hstep.2.2.2.2.2.1 with h0 | ⟨h1, h2⟩
            · exact Or.inl h0
            · exact Or.inr ⟨h1, by omega⟩
          · exact Or.inr ⟨le_trans ha_mono ha1, by omega⟩
        · rcases r7 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases hstep.2.2.2.2.2.2.1 w hw1 with ha | ⟨h1, h2⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1, by omega⟩
          · exact Or.inr ⟨le_trans ha_mono hw2, by omega⟩
        · rcases r8 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hstep.2.2.2.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by omega); exact Or.inr g4]⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hinv pre acc has_bits hy0_bits (Or.inl hc0_bits)
  set res := pre.foldl addBitsStep acc
  have ha11_len : acc.1.1.length ≤ L := (EncodedList.length_le Nat.bits acc.1.1).trans ha11_enc
  have ha12_len : acc.1.2.1.length ≤ L := (EncodedList.length_le Nat.bits acc.1.2.1).trans ha12_enc
  have ha22_len : acc.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2).trans ha22_enc
  have hr11_enc : (encodeList Nat.bits res.1.1).length ≤ (2 * L) * (2 * (L + 4) + 1) := by
    refine (enc_list_nat_le res.1.1 (L + 4) (fun w hw => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rcases r7 w hw with hw1 | ⟨_, hw2⟩
    · exact (enc_list_nat_member_bits hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hr12_enc : (encodeList Nat.bits res.1.2.1).length ≤ L * (2 * L + 1) :=
    (enc_list_nat_le res.1.2.1 L (fun y hy => hy0_bits y (r5 y hy))).trans (Nat.mul_le_mul_right _ (r3.trans ha12_len))
  have hr1c_bits : res.1.2.2.bits.length ≤ L + 4 := by
    rcases r6 with heq | ⟨_, hlt⟩
    · rw [heq]; omega
    · exact hmax_bits _ hlt
  have hrg_len : ∀ g ∈ res.2.2, (enc g).length ≤ 5 * (L + 4) + 10 := fun g hg => by
    rcases r8 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · have ha : g.2.1.bits.length ≤ L + 4 := by rcases g2 with h | h <;> [exact hmax_bits _ h; omega]
      have hb : g.2.2.1.bits.length ≤ L + 4 := by rcases g3 with h | h <;> [exact hmax_bits _ h; omega]
      have hc : g.2.2.2.bits.length ≤ L + 4 := by rcases g4 with h | h <;> [exact hmax_bits _ h; omega]
      exact enc_rgate_le g (L + 4) g1 ha hb hc
  have hr22_enc : (encodeList (enc (α := RGate)) res.2.2).length ≤ (9 * L) * (2 * (5 * (L + 4) + 10) + 1) :=
    (EncodedList.length_bound (enc (α := RGate)) res.2.2 (5 * (L + 4) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hr21_bits : res.2.1.bits.length ≤ L + 4 :=
    (NatBinary.length_mono r1).trans ((NatBinary.add_length acc.2.1 (5 * pre.length)).trans (by omega))
  change (encodePair (encodePair (encodeList Nat.bits) (encodePair (encodeList Nat.bits) Nat.bits))
      (encodePair Nat.bits (encodeList (enc (α := RGate)))) res).length ≤
      (200 * X ^ 2 + 800 * X + 100).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

@[fun_prop] theorem addBitsFold_poly :
    Poly (fun x : List ℕ × ((List ℕ × List ℕ × ℕ) × BState) => x.1.foldl addBitsStep x.2) :=
  ⟨addBitsFoldProg⟩

@[fun_prop] theorem addBitsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → (List ℕ × List ℕ × ℕ) × BState}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl addBitsStep (init x)) :=
  Poly.comp (f := fun p : List ℕ × ((List ℕ × List ℕ × ℕ) × BState) => p.1.foldl addBitsStep p.2)
    addBitsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem addBitsAux_poly :
    Poly (fun x : List ℕ × (List ℕ × (ℕ × BState)) => addBitsAux x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold addBitsAux; fun_prop
@[fun_prop] theorem addBitsAux_poly_comp {α : Type} [Coding α]
    {xs ys : α → List ℕ} {cin : α → ℕ} {st : α → BState}
    (hxs : Poly xs) (hys : Poly ys) (hc : Poly cin) (hst : Poly st) :
    Poly (fun x => addBitsAux (xs x) (ys x) (cin x) (st x)) :=
  Poly.comp (f := fun p : List ℕ × (List ℕ × (ℕ × BState)) => addBitsAux p.1 p.2.1 p.2.2.1 p.2.2.2)
    addBitsAux_poly (Poly.pair hxs (Poly.pair hys (Poly.pair hc hst)))

@[fun_prop] theorem subLtBits_poly :
    Poly (fun x : List ℕ × (List ℕ × BState) => subLtBits x.1 x.2.1 x.2.2) := by
  unfold subLtBits; fun_prop
@[fun_prop] theorem subLtBits_poly_comp {α : Type} [Coding α]
    {xs ys : α → List ℕ} {st : α → BState}
    (hxs : Poly xs) (hys : Poly ys) (hst : Poly st) :
    Poly (fun x => subLtBits (xs x) (ys x) (st x)) :=
  Poly.comp (f := fun p : List ℕ × (List ℕ × BState) => subLtBits p.1 p.2.1 p.2.2)
    subLtBits_poly (Poly.pair hxs (Poly.pair hys hst))

@[fun_prop] theorem muxBitsStep_poly :
    Poly (fun x : ℕ × (((List ℕ × List ℕ) × BState) × ℕ) => muxBitsStep x.1 x.2.1 x.2.2) := by
  simp only [muxBitsStep, List.drop_one]; fun_prop

noncomputable def muxBitsFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := ℕ × ((List ℕ × List ℕ) × BState))))
      (enc (α := ℕ × ((List ℕ × List ℕ) × BState)))
      (fun x : List ℕ × (ℕ × ((List ℕ × List ℕ) × BState)) =>
        x.1.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) x.2) := by
  have hstep : Poly (fun x : (ℕ × ((List ℕ × List ℕ) × BState)) × ℕ => (x.1.1, muxBitsStep x.1.1 x.1.2 x.2)) := by
    fun_prop
  refine PolyProgram.listFold hstep.program 0 (150 * X ^ 2 + 600 * X + 100) (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le Nat.bits as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have has_bits : ∀ x ∈ pre, x.bits.length ≤ L := fun x hx => by
    have hmem : x ∈ as := by rw [he]; exact List.mem_append.mpr (Or.inl hx)
    exact (enc_list_nat_member_bits hmem).trans (by simp [L, enc, Coding.encode, encodePair_length]; omega)
  have hacc_len : (encodePair Nat.bits (encodePair (encodePair (encodeList Nat.bits) (encodeList Nat.bits))
      (encodePair Nat.bits (encodeList (enc (α := RGate))))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have ha11_enc : (encodeList Nat.bits acc.2.1.1).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha12_enc : (encodeList Nat.bits acc.2.1.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have ha22_enc : (encodeList (enc (α := RGate)) acc.2.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hsel_bits : acc.1.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hs0_bits : acc.2.2.1.bits.length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hy0_bits : ∀ y ∈ acc.2.1.2, y.bits.length ≤ L := fun y hy =>
    (enc_list_nat_member_bits hy).trans ha12_enc
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have h3_bits : (3 * pre.length).bits.length ≤ L + 2 := by
    have hm := NatBinary.mul_length 3 pre.length
    have h3 : (3 : ℕ).bits.length = 2 := rfl
    omega
  have hmax_bits : ∀ w, w < acc.2.2.1 + 3 * pre.length → w.bits.length ≤ L + 3 := fun w hw =>
    (NatBinary.length_mono hw.le).trans ((NatBinary.add_length acc.2.2.1 (3 * pre.length)).trans (by omega))
  have hinv : ∀ (ls : List ℕ) (a : ℕ × ((List ℕ × List ℕ) × BState)),
      a.1.bits.length ≤ L →
      (∀ x ∈ ls, x.bits.length ≤ L) →
      (∀ y ∈ a.2.1.2, y.bits.length ≤ L) →
      let r := ls.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) a
      r.1 = a.1 ∧
      r.2.2.1 ≤ a.2.2.1 + 3 * ls.length ∧
      r.2.1.1.length ≤ a.2.1.1.length + ls.length ∧
      r.2.1.2.length ≤ a.2.1.2.length ∧
      r.2.2.2.length ≤ a.2.2.2.length + 5 * ls.length ∧
      (∀ y ∈ r.2.1.2, y ∈ a.2.1.2) ∧
      (∀ w ∈ r.2.1.1, w ∈ a.2.1.1 ∨ (a.2.2.1 ≤ w ∧ w < a.2.2.1 + 3 * ls.length)) ∧
      (∀ g ∈ r.2.2.2, g ∈ a.2.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.2.1 + 3 * ls.length ∨ g.2.1.bits.length ≤ L) ∧
         (g.2.2.1 < a.2.2.1 + 3 * ls.length ∨ g.2.2.1.bits.length ≤ L) ∧
         (g.2.2.2 < a.2.2.1 + 3 * ls.length ∨ g.2.2.2.bits.length ≤ L))) := by
    intro ls
    induction ls with
    | nil =>
        intro a _ _ _
        simp only [List.foldl_nil, List.length_nil]
        exact ⟨trivial, by omega, le_rfl, le_rfl, le_rfl, fun _ h => h, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a ha1 hls hay
        simp only [List.foldl_cons, List.length_cons]
        have hx : x.bits.length ≤ L := hls x List.mem_cons_self
        have hy_bits : (a.2.1.2.head?.getD 0).bits.length ≤ L := by
          cases hys : a.2.1.2 with
          | nil => simp
          | cons y ys => exact hay y (hys ▸ List.mem_cons_self)
        have hmb := muxBit_bound a.1 x (a.2.1.2.head?.getD 0) a.2.2 L (Or.inl ha1) (Or.inl hx) (Or.inl hy_bits)
        dsimp only at hmb
        have hstep : (muxBitsStep a.1 a.2 x).2.1 ≤ a.2.2.1 + 3 ∧
            (muxBitsStep a.1 a.2 x).1.1.length ≤ a.2.1.1.length + 1 ∧
            (muxBitsStep a.1 a.2 x).1.2.length ≤ a.2.1.2.length ∧
            (muxBitsStep a.1 a.2 x).2.2.length ≤ a.2.2.2.length + 5 ∧
            (∀ y ∈ (muxBitsStep a.1 a.2 x).1.2, y ∈ a.2.1.2) ∧
            (∀ w ∈ (muxBitsStep a.1 a.2 x).1.1, w ∈ a.2.1.1 ∨ (a.2.2.1 ≤ w ∧ w < a.2.2.1 + 3)) ∧
            (∀ g ∈ (muxBitsStep a.1 a.2 x).2.2, g ∈ a.2.2.2 ∨
              (g.1 ≤ 4 ∧
               (g.2.1 < a.2.2.1 + 3 ∨ g.2.1.bits.length ≤ L) ∧
               (g.2.2.1 < a.2.2.1 + 3 ∨ g.2.2.1.bits.length ≤ L) ∧
               (g.2.2.2 < a.2.2.1 + 3 ∨ g.2.2.2.bits.length ≤ L))) := by
          dsimp only [muxBitsStep]
          refine ⟨hmb.1.le, by simp, by simp [List.length_drop], hmb.2.1.le,
            fun y hy => List.mem_of_mem_drop hy, fun w hw => ?_, hmb.2.2.2⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Or.inr ⟨by rw [hmb.2.2.1]; omega, by rw [hmb.2.2.1]; omega⟩
          · exact Or.inl hw'
        obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ :=
          ih (a.1, muxBitsStep a.1 a.2 x) ha1 (fun z hz => hls z (List.mem_cons_of_mem _ hz))
            (fun y hy => hay y (hstep.2.2.2.2.1 y hy))
        dsimp only at r0 r1 r2 r3 r4 r5 r6 r7
        have ha_mono : a.2.2.1 ≤ (muxBitsStep a.1 a.2 x).2.1 := by dsimp only [muxBitsStep]; omega
        have hdist3 : 3 * (ls.length + 1) = 3 + 3 * ls.length := by ring
        have hdist5 : 5 * (ls.length + 1) = 5 + 5 * ls.length := by ring
        refine ⟨r0, by rw [hdist3]; omega, by omega, by omega, by rw [hdist5]; omega,
          fun y hy => hstep.2.2.2.2.1 y (r5 y hy), fun w hw => ?_, fun g hg => ?_⟩
        · rcases r6 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases hstep.2.2.2.2.2.1 w hw1 with ha | ⟨h1, h2⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1, by rw [hdist3]; omega⟩
          · exact Or.inr ⟨le_trans ha_mono hw2, by rw [hdist3]; omega⟩
        · rcases r7 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hstep.2.2.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g4]⟩
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := hinv pre acc hsel_bits has_bits hy0_bits
  set res := pre.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) acc
  have ha11_len : acc.2.1.1.length ≤ L := (EncodedList.length_le Nat.bits acc.2.1.1).trans ha11_enc
  have ha12_len : acc.2.1.2.length ≤ L := (EncodedList.length_le Nat.bits acc.2.1.2).trans ha12_enc
  have ha22_len : acc.2.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2.2).trans ha22_enc
  have hr11_enc : (encodeList Nat.bits res.2.1.1).length ≤ (2 * L) * (2 * (L + 3) + 1) := by
    refine (enc_list_nat_le res.2.1.1 (L + 3) (fun w hw => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rcases r6 w hw with hw1 | ⟨_, hw2⟩
    · exact (enc_list_nat_member_bits hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hr12_enc : (encodeList Nat.bits res.2.1.2).length ≤ L * (2 * L + 1) :=
    (enc_list_nat_le res.2.1.2 L (fun y hy => hy0_bits y (r5 y hy))).trans (Nat.mul_le_mul_right _ (r3.trans ha12_len))
  have hrg_len : ∀ g ∈ res.2.2.2, (enc g).length ≤ 5 * (L + 3) + 10 := fun g hg => by
    rcases r7 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · have ha : g.2.1.bits.length ≤ L + 3 := by rcases g2 with h | h <;> [exact hmax_bits _ h; omega]
      have hb : g.2.2.1.bits.length ≤ L + 3 := by rcases g3 with h | h <;> [exact hmax_bits _ h; omega]
      have hc : g.2.2.2.bits.length ≤ L + 3 := by rcases g4 with h | h <;> [exact hmax_bits _ h; omega]
      exact enc_rgate_le g (L + 3) g1 ha hb hc
  have hr22_enc : (encodeList (enc (α := RGate)) res.2.2.2).length ≤ (6 * L) * (2 * (5 * (L + 3) + 10) + 1) :=
    (EncodedList.length_bound (enc (α := RGate)) res.2.2.2 (5 * (L + 3) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hr21_bits : res.2.2.1.bits.length ≤ L + 3 :=
    (NatBinary.length_mono r1).trans ((NatBinary.add_length acc.2.2.1 (3 * pre.length)).trans (by omega))
  have hr0_bits : res.1.bits.length ≤ L := by rw [r0]; exact hsel_bits
  change (encodePair Nat.bits (encodePair (encodePair (encodeList Nat.bits) (encodeList Nat.bits))
      (encodePair Nat.bits (encodeList (enc (α := RGate))))) res).length ≤
      (150 * X ^ 2 + 600 * X + 100).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

@[fun_prop] theorem muxBitsFold_poly :
    Poly (fun x : List ℕ × (ℕ × ((List ℕ × List ℕ) × BState)) =>
      x.1.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) x.2) :=
  ⟨muxBitsFoldProg⟩

@[fun_prop] theorem muxBitsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → ℕ × ((List ℕ × List ℕ) × BState)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) (init x)) :=
  Poly.comp (f := fun p : List ℕ × (ℕ × ((List ℕ × List ℕ) × BState)) =>
      p.1.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) p.2)
    muxBitsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem muxBits_poly :
    Poly (fun x : ℕ × (List ℕ × (List ℕ × BState)) => muxBits x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have h : (fun x : ℕ × (List ℕ × (List ℕ × BState)) => muxBits x.1 x.2.1 x.2.2.1 x.2.2.2) =
      fun x =>
        let r := (x.2.1.foldl (fun p b => (p.1, muxBitsStep p.1 p.2 b)) (x.1, (([], x.2.2.1), x.2.2.2))).2
        (r.1.1.reverse, r.2) := by
    funext x
    simp only [muxBits, ← foldl_with_ctx]
  rw [h]; fun_prop
@[fun_prop] theorem muxBits_poly_comp {α : Type} [Coding α]
    {sel : α → ℕ} {xs ys : α → List ℕ} {st : α → BState}
    (hs : Poly sel) (hxs : Poly xs) (hys : Poly ys) (hst : Poly st) :
    Poly (fun x => muxBits (sel x) (xs x) (ys x) (st x)) :=
  Poly.comp (f := fun p : ℕ × (List ℕ × (List ℕ × BState)) => muxBits p.1 p.2.1 p.2.2.1 p.2.2.2)
    muxBits_poly (Poly.pair hs (Poly.pair hxs (Poly.pair hys hst)))

def natToBoolsStep (st : ℕ × List Bool) (_ : Bool) : ℕ × List Bool :=
  (st.1 / 2, decide (st.1 % 2 = 1) :: st.2)

@[fun_prop] theorem natToBoolsStep_poly :
    Poly (fun x : (ℕ × List Bool) × Bool => natToBoolsStep x.1 x.2) := by
  unfold natToBoolsStep; fun_prop

noncomputable def natToBoolsFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × List Bool)))
      (enc (α := ℕ × List Bool))
      (fun x : List Bool × (ℕ × List Bool) => x.1.foldl natToBoolsStep x.2) := by
  refine PolyProgram.listFoldLinear natToBoolsStep_poly.program false 1 (fun st b => ?_)
  change (enc (natToBoolsStep st b)).length ≤ (enc st).length + 1 * (2 * (enc b).length + 1)
  have hdiv : (st.1 / 2).bits.length ≤ st.1.bits.length := NatBinary.length_mono (Nat.div_le_self _ _)
  have hb : (enc b).length = 1 := rfl
  simp only [natToBoolsStep, enc, Coding.encode, encodePair_length, EncodedList.cons_length, encodeBool,
    List.length_cons, List.length_nil] at *
  omega

@[fun_prop] theorem natToBoolsFold_poly :
    Poly (fun x : List Bool × (ℕ × List Bool) => x.1.foldl natToBoolsStep x.2) :=
  ⟨natToBoolsFoldProg⟩

@[fun_prop] theorem natToBoolsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × List Bool}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl natToBoolsStep (init x)) :=
  Poly.comp (f := fun p : List Bool × (ℕ × List Bool) => p.1.foldl natToBoolsStep p.2)
    natToBoolsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem natToBools_poly :
    Poly (fun x : List Bool × ℕ => natToBools x.1 x.2) := by
  have h : (fun x : List Bool × ℕ => natToBools x.1 x.2) =
      fun x => (x.1.foldl natToBoolsStep (x.2, [])).2.reverse := by
    funext x; rfl
  rw [h]; fun_prop
@[fun_prop] theorem natToBools_poly_comp {α : Type} [Coding α] {cap : α → List Bool} {n : α → ℕ}
    (hc : Poly cap) (hn : Poly n) : Poly (fun x => natToBools (cap x) (n x)) :=
  Poly.comp (f := fun p : List Bool × ℕ => natToBools p.1 p.2) natToBools_poly (Poly.pair hc hn)

lemma natToBools_congr_length :
    ∀ (c1 c2 : List Bool) (n : ℕ), c1.length = c2.length → natToBools c1 n = natToBools c2 n := by
  have hfold : ∀ (c1 c2 : List Bool) (st : ℕ × List Bool), c1.length = c2.length →
      c1.foldl (fun st _ => (st.1 / 2, decide (st.1 % 2 = 1) :: st.2)) st =
      c2.foldl (fun st _ => (st.1 / 2, decide (st.1 % 2 = 1) :: st.2)) st := by
    intro c1
    induction c1 with
    | nil =>
        intro c2 st hlen
        cases c2 with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons _ c1 ih =>
        intro c2 st hlen
        cases c2 with
        | nil => simp at hlen
        | cons _ c2 =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            simp only [List.foldl_cons]
            exact ih c2 _ hlen
  intro c1 c2 n hlen
  unfold natToBools
  rw [hfold c1 c2 (n, []) hlen]

private lemma notBits_bound_any (xs : List ℕ) (st : BState) (B : ℕ)
    (hxs : ∀ x ∈ xs, x.bits.length ≤ B ∨ x < st.1) :
    let r := notBits xs st
    r.1.length = xs.length ∧
    r.2.1 = st.1 + xs.length ∧
    r.2.2.length = st.2.length + 2 * xs.length ∧
    (∀ w ∈ r.1, st.1 ≤ w ∧ w < st.1 + xs.length) ∧
    (∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧
       (g.2.1 < st.1 + xs.length ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + xs.length ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + xs.length ∨ g.2.2.2.bits.length ≤ B))) := by
  have hfold : ∀ (ls : List ℕ) (a : List ℕ × BState),
      (∀ x ∈ ls, x.bits.length ≤ B ∨ x < a.2.1) →
      let r := ls.foldl notBitsStep a
      r.1.length = a.1.length + ls.length ∧
      r.2.1 = a.2.1 + ls.length ∧
      r.2.2.length = a.2.2.length + 2 * ls.length ∧
      (∀ w ∈ r.1, w ∈ a.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.1 + ls.length ∨ g.2.1.bits.length ≤ B) ∧
         (g.2.2.1 < a.2.1 + ls.length ∨ g.2.2.1.bits.length ≤ B) ∧
         (g.2.2.2 < a.2.1 + ls.length ∨ g.2.2.2.bits.length ≤ B))) := by
    intro ls
    induction ls with
    | nil => intro a _; exact ⟨rfl, rfl, rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hls
        simp only [List.foldl_cons, List.length_cons]
        have hx := hls x List.mem_cons_self
        have ha_mono : a.2.1 ≤ (notBitsStep a x).2.1 := by dsimp only [notBitsStep, notBit]; omega
        have hstep : (notBitsStep a x).1.length = a.1.length + 1 ∧
            (notBitsStep a x).2.1 = a.2.1 + 1 ∧
            (notBitsStep a x).2.2.length = a.2.2.length + 2 ∧
            (∀ w ∈ (notBitsStep a x).1, w ∈ a.1 ∨ w = a.2.1) ∧
            (∀ g ∈ (notBitsStep a x).2.2, g ∈ a.2.2 ∨
              (g.1 ≤ 4 ∧
               (g.2.1 < a.2.1 + 1 ∨ g.2.1.bits.length ≤ B) ∧
               (g.2.2.1 < a.2.1 + 1 ∨ g.2.2.1.bits.length ≤ B) ∧
               (g.2.2.2 < a.2.1 + 1 ∨ g.2.2.2.bits.length ≤ B))) := by
          simp only [notBitsStep, notBit, rgX, rgCnot]
          refine ⟨by simp, by simp, by simp, fun w hw => ?_, fun g hg => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hw' <;> [exact Or.inr rfl; exact Or.inl hw']
          · rcases List.mem_cons.mp hg with rfl | hg1
            · exact Or.inr ⟨by norm_num, Or.inl (by simp only; omega), Or.inl (by simp only; omega), Or.inr (by simp)⟩
            · rcases List.mem_cons.mp hg1 with rfl | hg2
              · exact Or.inr ⟨by norm_num,
                  by rcases hx with h | h <;> [exact Or.inr h; exact Or.inl (by simp only; omega)],
                  Or.inl (by simp only; omega), Or.inr (by simp)⟩
              · exact Or.inl hg2
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih (notBitsStep a x) (fun y hy => by
          rcases hls y (List.mem_cons_of_mem _ hy) with h | h
          · exact Or.inl h
          · exact Or.inr (lt_of_lt_of_le h ha_mono))
        refine ⟨by omega, by omega, by omega, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases hstep.2.2.2.1 w hw1 with ha | rfl
            · exact Or.inl ha
            · exact Or.inr ⟨le_rfl, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
        · rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hstep.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by omega); exact Or.inr g4]⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := hfold xs ([], st) hxs
  dsimp only [notBits]
  refine ⟨by simp [r1], r2, r3, fun w hw => ?_, r5⟩
  rcases r4 w (List.mem_reverse.mp hw) with h | ⟨h1, h2⟩
  · cases h
  · exact ⟨h1, h2⟩

private lemma addBitsAux_bound_any (xs ys : List ℕ) (cin : ℕ) (st : BState) (B : ℕ)
    (hxs : ∀ x ∈ xs, x.bits.length ≤ B ∨ x < st.1)
    (hys : ∀ y ∈ ys, y.bits.length ≤ B ∨ y < st.1)
    (hc : cin.bits.length ≤ B ∨ cin < st.1) :
    let r := addBitsAux xs ys cin st
    r.1.1.length = xs.length ∧
    r.2.1 = st.1 + 5 * xs.length ∧
    r.2.2.length ≤ st.2.length + 8 * xs.length ∧
    (∀ w ∈ r.1.1, st.1 ≤ w ∧ w < st.1 + 5 * xs.length) ∧
    (r.1.2 = cin ∨ (st.1 ≤ r.1.2 ∧ r.1.2 < st.1 + 5 * xs.length)) ∧
    (∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧
       (g.2.1 < st.1 + 5 * xs.length ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + 5 * xs.length ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + 5 * xs.length ∨ g.2.2.2.bits.length ≤ B))) := by
  have hfold : ∀ (ls : List ℕ) (a : (List ℕ × List ℕ × ℕ) × BState),
      (∀ x ∈ ls, x.bits.length ≤ B ∨ x < a.2.1) →
      (∀ y ∈ a.1.2.1, y.bits.length ≤ B ∨ y < a.2.1) →
      a.1.2.2.bits.length ≤ B ∨ a.1.2.2 < a.2.1 →
      let r := ls.foldl addBitsStep a
      r.2.1 = a.2.1 + 5 * ls.length ∧
      r.1.1.length = a.1.1.length + ls.length ∧
      r.2.2.length ≤ a.2.2.length + 8 * ls.length ∧
      (r.1.2.2 = a.1.2.2 ∨ (a.2.1 ≤ r.1.2.2 ∧ r.1.2.2 < a.2.1 + 5 * ls.length)) ∧
      (∀ w ∈ r.1.1, w ∈ a.1.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 5 * ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.1 + 5 * ls.length ∨ g.2.1.bits.length ≤ B) ∧
         (g.2.2.1 < a.2.1 + 5 * ls.length ∨ g.2.2.1.bits.length ≤ B) ∧
         (g.2.2.2 < a.2.1 + 5 * ls.length ∨ g.2.2.2.bits.length ≤ B))) := by
    intro ls
    induction ls with
    | nil =>
        intro a _ _ _
        simp only [List.foldl_nil, List.length_nil]
        exact ⟨rfl, rfl, le_rfl, Or.inl trivial, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hls hay hacin
        simp only [List.foldl_cons, List.length_cons]
        have hx := hls x List.mem_cons_self
        have hy_b : (a.1.2.1.head?.getD 0).bits.length ≤ B ∨ a.1.2.1.head?.getD 0 < a.2.1 := by
          cases hys' : a.1.2.1 with
          | nil => exact Or.inl (by simp)
          | cons y ys => exact hay y (hys' ▸ List.mem_cons_self)
        have hfa := fullAdder_bound x (a.1.2.1.head?.getD 0) a.1.2.2 a.2 B hx hy_b hacin
        dsimp only at hfa
        have ha_mono : a.2.1 ≤ (addBitsStep a x).2.1 := by dsimp only [addBitsStep]; omega
        have hay' : ∀ y ∈ (addBitsStep a x).1.2.1, y.bits.length ≤ B ∨ y < (addBitsStep a x).2.1 := by
          intro y hy
          rcases hay y (List.mem_of_mem_drop hy) with h | h
          · exact Or.inl h
          · exact Or.inr (lt_of_lt_of_le h ha_mono)
        have hacin' : (addBitsStep a x).1.2.2.bits.length ≤ B ∨ (addBitsStep a x).1.2.2 < (addBitsStep a x).2.1 := by
          dsimp only [addBitsStep]
          exact Or.inr (lt_of_lt_of_le hfa.2.2.2.2.2.1 hfa.1.symm.le)
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ :=
          ih (addBitsStep a x) (fun z hz => by
            rcases hls z (List.mem_cons_of_mem _ hz) with h | h
            · exact Or.inl h
            · exact Or.inr (lt_of_lt_of_le h ha_mono)) hay' hacin'
        dsimp only [addBitsStep] at r1 r2 r3 r4 r5 r6 ha_mono ⊢
        have hdist5 : 5 * (ls.length + 1) = 5 + 5 * ls.length := by ring
        have hdist8 : 8 * (ls.length + 1) = 8 + 8 * ls.length := by ring
        refine ⟨by rw [hdist5]; omega, by rw [r2]; simp; omega, by rw [hdist8]; omega, ?_, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 with heq | ⟨ha1, ha2⟩
          · rw [heq]; exact Or.inr ⟨hfa.2.2.2.2.1, by rw [hdist5]; omega⟩
          · exact Or.inr ⟨le_trans ha_mono ha1, by rw [hdist5]; omega⟩
        · rcases r5 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases List.mem_cons.mp hw1 with rfl | hw'
            · exact Or.inr ⟨hfa.2.2.1, by rw [hdist5]; omega⟩
            · exact Or.inl hw'
          · exact Or.inr ⟨le_trans ha_mono hw2, by rw [hdist5]; omega⟩
        · rcases r6 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hfa.2.2.2.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by rw [hdist5]; omega); exact Or.inr g4]⟩
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hfold xs (([], ys, cin), st) hxs hys hc
  dsimp only [addBitsAux]
  refine ⟨by simp [r2], r1, r3, fun w hw => ?_, r4, r6⟩
  rcases r5 w (List.mem_reverse.mp hw) with h | ⟨h1, h2⟩
  · cases h
  · exact ⟨h1, h2⟩

private lemma muxBits_bound_any (sel : ℕ) (xs ys : List ℕ) (st : BState) (B : ℕ)
    (hs : sel.bits.length ≤ B ∨ sel < st.1)
    (hxs : ∀ x ∈ xs, x.bits.length ≤ B ∨ x < st.1)
    (hys : ∀ y ∈ ys, y.bits.length ≤ B ∨ y < st.1) :
    let r := muxBits sel xs ys st
    r.1.length = xs.length ∧
    r.2.1 = st.1 + 3 * xs.length ∧
    r.2.2.length = st.2.length + 5 * xs.length ∧
    (∀ w ∈ r.1, st.1 ≤ w ∧ w < st.1 + 3 * xs.length) ∧
    (∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧
       (g.2.1 < st.1 + 3 * xs.length ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + 3 * xs.length ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + 3 * xs.length ∨ g.2.2.2.bits.length ≤ B))) := by
  have hfold : ∀ (ls : List ℕ) (a : (List ℕ × List ℕ) × BState),
      (sel.bits.length ≤ B ∨ sel < a.2.1) →
      (∀ x ∈ ls, x.bits.length ≤ B ∨ x < a.2.1) →
      (∀ y ∈ a.1.2, y.bits.length ≤ B ∨ y < a.2.1) →
      let r := ls.foldl (muxBitsStep sel) a
      r.2.1 = a.2.1 + 3 * ls.length ∧
      r.1.1.length = a.1.1.length + ls.length ∧
      r.2.2.length = a.2.2.length + 5 * ls.length ∧
      (∀ w ∈ r.1.1, w ∈ a.1.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 3 * ls.length)) ∧
      (∀ g ∈ r.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.1 + 3 * ls.length ∨ g.2.1.bits.length ≤ B) ∧
         (g.2.2.1 < a.2.1 + 3 * ls.length ∨ g.2.2.1.bits.length ≤ B) ∧
         (g.2.2.2 < a.2.1 + 3 * ls.length ∨ g.2.2.2.bits.length ≤ B))) := by
    intro ls
    induction ls with
    | nil =>
        intro a _ _ _
        simp only [List.foldl_nil, List.length_nil]
        exact ⟨rfl, rfl, rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hsel hls hay
        simp only [List.foldl_cons, List.length_cons]
        have hx := hls x List.mem_cons_self
        have hy_b : (a.1.2.head?.getD 0).bits.length ≤ B ∨ a.1.2.head?.getD 0 < a.2.1 := by
          cases hys' : a.1.2 with
          | nil => exact Or.inl (by simp)
          | cons y ys => exact hay y (hys' ▸ List.mem_cons_self)
        have hmb := muxBit_bound sel x (a.1.2.head?.getD 0) a.2 B hsel hx hy_b
        dsimp only at hmb
        have ha_mono : a.2.1 ≤ (muxBitsStep sel a x).2.1 := by dsimp only [muxBitsStep]; omega
        have hay' : ∀ y ∈ (muxBitsStep sel a x).1.2, y.bits.length ≤ B ∨ y < (muxBitsStep sel a x).2.1 := by
          intro y hy
          rcases hay y (List.mem_of_mem_drop hy) with h | h
          · exact Or.inl h
          · exact Or.inr (lt_of_lt_of_le h ha_mono)
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih (muxBitsStep sel a x)
          (by rcases hsel with h | h <;> [exact Or.inl h; exact Or.inr (lt_of_lt_of_le h ha_mono)])
          (fun z hz => by
            rcases hls z (List.mem_cons_of_mem _ hz) with h | h
            · exact Or.inl h
            · exact Or.inr (lt_of_lt_of_le h ha_mono)) hay'
        dsimp only [muxBitsStep] at r1 r2 r3 r4 r5 ha_mono ⊢
        have hdist3 : 3 * (ls.length + 1) = 3 + 3 * ls.length := by ring
        have hdist5 : 5 * (ls.length + 1) = 5 + 5 * ls.length := by ring
        refine ⟨by rw [hdist3]; omega, by rw [r2]; simp; omega, by rw [hdist5]; omega, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 w hw with hw1 | ⟨hw2, hw3⟩
          · rcases List.mem_cons.mp hw1 with rfl | hw'
            · exact Or.inr ⟨by omega, by rw [hdist3]; omega⟩
            · exact Or.inl hw'
          · exact Or.inr ⟨le_trans ha_mono hw2, by rw [hdist3]; omega⟩
        · rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hmb.2.2.2 g hg1 with ha | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ha
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by rw [hdist3]; omega); exact Or.inr g4]⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := hfold xs (([], ys), st) hs hxs hys
  dsimp only [muxBits]
  refine ⟨by rw [List.length_reverse, r2]; simp, r1, r3, fun w hw => ?_, r5⟩
  rcases r4 w (List.mem_reverse.mp hw) with h | ⟨h1, h2⟩
  · cases h
  · exact ⟨h1, h2⟩

private lemma subLtBits_bound_any (xs ys : List ℕ) (st : BState) (B : ℕ)
    (hxs : ∀ x ∈ xs, x.bits.length ≤ B ∨ x < st.1)
    (hys : ∀ y ∈ ys, y.bits.length ≤ B ∨ y < st.1) :
    let r := subLtBits xs ys st
    r.1.1.length = xs.length ∧
    r.2.1 = st.1 + ys.length + 5 * xs.length + 2 ∧
    r.2.2.length ≤ st.2.length + 2 * ys.length + 8 * xs.length + 3 ∧
    (∀ w ∈ r.1.1, st.1 ≤ w ∧ w < st.1 + ys.length + 5 * xs.length + 2) ∧
    (st.1 ≤ r.1.2 ∧ r.1.2 < st.1 + ys.length + 5 * xs.length + 2) ∧
    (∀ g ∈ r.2.2, g ∈ st.2 ∨
      (g.1 ≤ 4 ∧
       (g.2.1 < st.1 + ys.length + 5 * xs.length + 2 ∨ g.2.1.bits.length ≤ B) ∧
       (g.2.2.1 < st.1 + ys.length + 5 * xs.length + 2 ∨ g.2.2.1.bits.length ≤ B) ∧
       (g.2.2.2 < st.1 + ys.length + 5 * xs.length + 2 ∨ g.2.2.2.bits.length ≤ B))) := by
  dsimp only [subLtBits]
  set p1 := notBits ys st
  have h1 := notBits_bound_any ys st B hys
  dsimp only at h1
  set p2 := constBit true p1.2
  have hp2_1 : p2.1 = p1.2.1 := rfl
  have hp2_s : p2.2.1 = p1.2.1 + 1 := rfl
  have hp2_g : p2.2.2 = rgX p1.2.1 :: p1.2.2 := rfl
  have hp2_gl : p2.2.2.length = p1.2.2.length + 1 := rfl
  have hxs' : ∀ x ∈ xs, x.bits.length ≤ B ∨ x < p2.2.1 := fun x hx => by
    rcases hxs x hx with h | h <;> [exact Or.inl h; exact Or.inr (by rw [hp2_s, h1.2.1]; omega)]
  have hp1' : ∀ y ∈ p1.1, y.bits.length ≤ B ∨ y < p2.2.1 := fun y hy =>
    Or.inr (by have := (h1.2.2.2.1 y hy).2; rw [hp2_s, h1.2.1]; omega)
  have h3 := addBitsAux_bound_any xs p1.1 p2.1 p2.2 B hxs' hp1' (Or.inr (by rw [hp2_1, hp2_s]; omega))
  dsimp only at h3
  set p3 := addBitsAux xs p1.1 p2.1 p2.2
  set p4 := notBit p3.1.2 p3.2
  have hp4_1 : p4.1 = p3.2.1 := rfl
  have hp4_s : p4.2.1 = p3.2.1 + 1 := rfl
  have hp4_g : p4.2.2 = rgX p3.2.1 :: rgCnot p3.1.2 p3.2.1 :: p3.2.2 := rfl
  have hp3_s_eq : p3.2.1 = st.1 + ys.length + 5 * xs.length + 1 := by rw [h3.2.1, hp2_s, h1.2.1]; ring
  have hb0 : (0 : ℕ).bits.length = 0 := rfl
  refine ⟨h3.1, by simp [p4, notBit]; omega, by simp [hp4_g]; linarith [h3.2.2.1, hp2_gl, h1.2.2.1],
    fun w hw => ?_, ?_, fun g hg => ?_⟩
  · have := h3.2.2.2.1 w hw; rw [hp2_s, h1.2.1] at this; omega
  · simp only [hp4_1]; omega
  · rw [hp4_g] at hg
    rcases List.mem_cons.mp hg with rfl | hg1
    · exact Or.inr ⟨by norm_num [rgX], Or.inl (by simp only [rgX]; omega),
        Or.inr (by simp [rgX, hb0]), Or.inr (by simp [rgX, hb0])⟩
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · refine Or.inr ⟨by norm_num [rgCnot], Or.inl ?_, Or.inl (by simp only [rgCnot]; omega), Or.inr (by simp [rgCnot, hb0])⟩
        rcases h3.2.2.2.2.1 with heq | ⟨_, hlt⟩
        · rw [rgCnot]; dsimp only; rw [heq, hp2_1, h1.2.1]; omega
        · simp only [rgCnot]; rw [hp2_s, h1.2.1] at hlt; omega
      · rcases h3.2.2.2.2.2 g hg2 with hp2m | ⟨g1, g2, g3, g4⟩
        · rw [hp2_g] at hp2m
          rcases List.mem_cons.mp hp2m with rfl | hp1m
          · exact Or.inr ⟨by norm_num [rgX], Or.inl (by simp only [rgX, h1.2.1]; omega),
              Or.inr (by simp [rgX, hb0]), Or.inr (by simp [rgX, hb0])⟩
          · rcases h1.2.2.2.2 g hp1m with hst | ⟨g1, g2, g3, g4⟩
            · exact Or.inl hst
            · exact Or.inr ⟨g1,
                by rcases g2 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
                by rcases g3 with h | h <;> [exact Or.inl (by omega); exact Or.inr h],
                by rcases g4 with h | h <;> [exact Or.inl (by omega); exact Or.inr h]⟩
        · exact Or.inr ⟨g1,
            by rcases g2 with h | h <;> [exact Or.inl (by rw [hp2_s, h1.2.1] at h; omega); exact Or.inr h],
            by rcases g3 with h | h <;> [exact Or.inl (by rw [hp2_s, h1.2.1] at h; omega); exact Or.inr h],
            by rcases g4 with h | h <;> [exact Or.inl (by rw [hp2_s, h1.2.1] at h; omega); exact Or.inr h]⟩

@[fun_prop] theorem divModStep_poly :
    Poly (fun x : (ℕ × List ℕ) × (((List ℕ × List ℕ) × BState) × ℕ) =>
      divModStep x.1.1 x.1.2 x.2.1 x.2.2) := by
  unfold divModStep; fun_prop

private lemma divModStep_unfold (z0 : ℕ) (nExt : List ℕ) (acc : (List ℕ × List ℕ) × BState) (b : ℕ) :
    divModStep z0 nExt acc b =
      let W := nExt.length - 1
      let remExt := b :: acc.1.2
      let sub := subLtBits remExt nExt acc.2
      let rem := muxBits sub.1.2 (remExt.take W) (sub.1.1.take W) sub.2
      let qbit := notBit sub.1.2 rem.2
      ((qbit.1 :: acc.1.1, rem.1), qbit.2) := rfl

attribute [local irreducible] divModStep

private lemma divModFold_step_poly :
    Poly (fun x : ((ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)) × ℕ =>
      (x.1.1, divModStep x.1.1.1 x.1.1.2 x.1.2 x.2)) :=
  Poly.pair (Poly.comp Poly.fst Poly.fst)
    (Poly.comp (f := fun p : (ℕ × List ℕ) × (((List ℕ × List ℕ) × BState) × ℕ) =>
        divModStep p.1.1 p.1.2 p.2.1 p.2.2)
      divModStep_poly (Poly.pair (Poly.pair (Poly.comp Poly.fst (Poly.comp Poly.fst Poly.fst))
        (Poly.comp Poly.snd (Poly.comp Poly.fst Poly.fst)))
        (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd)))

private lemma divModFold_inv (L : ℕ) (z0 : ℕ) (nExt : List ℕ) (ls : List ℕ) (a : (List ℕ × List ℕ) × BState)
    (hz0_bits : z0.bits.length ≤ L) (hn_len : nExt.length ≤ L) (hn_bits : ∀ y ∈ nExt, y.bits.length ≤ L)
    (hls : ∀ x ∈ ls, x.bits.length ≤ L) (ha12 : a.1.2.length ≤ L)
    (ha12b : ∀ w ∈ a.1.2, w.bits.length ≤ L ∨ w < a.2.1) :
    let M := L + 1
    let r := ls.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) ((z0, nExt), a)
    r.1 = (z0, nExt) ∧
    r.2.2.1 ≤ a.2.1 + 10 * M * ls.length ∧
    r.2.1.1.length ≤ a.1.1.length + ls.length ∧
    r.2.1.2.length ≤ L ∧
    r.2.2.2.length ≤ a.2.2.length + 16 * M * ls.length ∧
    (∀ w ∈ r.2.1.1, w ∈ a.1.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 10 * M * ls.length)) ∧
    (∀ w ∈ r.2.1.2, w ∈ a.1.2 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 10 * M * ls.length)) ∧
    (∀ g ∈ r.2.2.2, g ∈ a.2.2 ∨
      (g.1 ≤ 4 ∧
       (g.2.1 < a.2.1 + 10 * M * ls.length ∨ g.2.1.bits.length ≤ L) ∧
       (g.2.2.1 < a.2.1 + 10 * M * ls.length ∨ g.2.2.1.bits.length ≤ L) ∧
       (g.2.2.2 < a.2.1 + 10 * M * ls.length ∨ g.2.2.2.bits.length ≤ L))) := by
  set W := nExt.length - 1
  set M := L + 1
  induction ls generalizing a with
  | nil =>
      simp only [List.foldl_nil, List.length_nil]
      exact ⟨trivial, le_rfl, le_rfl, ha12, le_rfl, fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | cons b ls ih =>
      simp only [List.foldl_cons, List.length_cons]
      have hb : b.bits.length ≤ L := hls b List.mem_cons_self
      set remExt := b :: a.1.2
      have hremExt_len : remExt.length ≤ M := by simp [remExt, M]; omega
      have hremExt_b : ∀ w ∈ remExt, w.bits.length ≤ L ∨ w < a.2.1 := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Or.inl hb
        · exact ha12b w hw'
      have hsub := subLtBits_bound_any remExt nExt a.2 L hremExt_b (fun y hy => Or.inl (hn_bits y hy))
      dsimp only at hsub
      set sub := subLtBits remExt nExt a.2
      have hsub_s_eq : sub.2.1 = a.2.1 + nExt.length + 5 * remExt.length + 2 := hsub.2.1
      have hsub_s_ge : a.2.1 ≤ sub.2.1 := by omega
      have htake1_b : ∀ w ∈ remExt.take W, w.bits.length ≤ L ∨ w < sub.2.1 := fun w hw => by
        rcases hremExt_b w (List.mem_of_mem_take hw) with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_lt_of_le h hsub_s_ge)
      have htake2_b : ∀ w ∈ sub.1.1.take W, w.bits.length ≤ L ∨ w < sub.2.1 := fun w hw =>
        Or.inr ((hsub.2.2.2.1 w (List.mem_of_mem_take hw)).2.trans_le hsub_s_eq.symm.le)
      have hsub_lt_b : sub.1.2.bits.length ≤ L ∨ sub.1.2 < sub.2.1 :=
        Or.inr (hsub.2.2.2.2.1.2.trans_le hsub_s_eq.symm.le)
      have hm := muxBits_bound_any sub.1.2 (remExt.take W) (sub.1.1.take W) sub.2 L hsub_lt_b htake1_b htake2_b
      dsimp only at hm
      set rem := muxBits sub.1.2 (remExt.take W) (sub.1.1.take W) sub.2
      have hrem_len : rem.1.length ≤ L := by
        rw [hm.1]; exact (List.length_take_le W remExt).trans (by omega)
      set qbit := notBit sub.1.2 rem.2
      have hqbit_1 : qbit.1 = rem.2.1 := rfl
      have hqbit_s : qbit.2.1 = rem.2.1 + 1 := rfl
      have hqbit_g : qbit.2.2 = rgX rem.2.1 :: rgCnot sub.1.2 rem.2.1 :: rem.2.2 := rfl
      have hstep_s : qbit.2.1 ≤ a.2.1 + 10 * M := by
        have hw_le : (remExt.take W).length ≤ M := (List.length_take_le W remExt).trans (by omega)
        rw [hqbit_s, hm.2.1, hsub_s_eq]
        omega
      have hstep_g : qbit.2.2.length ≤ a.2.2.length + 16 * M := by
        have hw_le : (remExt.take W).length ≤ M := (List.length_take_le W remExt).trans (by omega)
        rw [hqbit_g]; simp only [List.length_cons]; omega
      have hrem_b : ∀ w ∈ rem.1, w.bits.length ≤ L ∨ w < qbit.2.1 := fun w hw =>
        Or.inr (by have := (hm.2.2.2.1 w hw).2; omega)
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := ih ((qbit.1 :: a.1.1, rem.1), qbit.2)
        (fun z hz => hls z (List.mem_cons_of_mem _ hz)) hrem_len hrem_b
      dsimp only at r1 r2 r4 r5 r6 r7
      have ha_qbit : a.2.1 ≤ qbit.2.1 := by omega
      have hdist10 : 10 * M * (ls.length + 1) = 10 * M + 10 * M * ls.length := by ring
      have hdist16 : 16 * M * (ls.length + 1) = 16 * M + 16 * M * ls.length := by ring
      have hb0 : (0 : ℕ).bits.length = 0 := rfl
      have hdm : divModStep z0 nExt a b = ((qbit.1 :: a.1.1, rem.1), qbit.2) :=
        divModStep_unfold z0 nExt a b
      simp_rw [hdm]
      refine ⟨r0, by rw [hdist10]; omega, by simp at r2; omega, r3, by rw [hdist16]; omega,
        fun w hw => ?_, fun w hw => ?_, fun g hg => ?_⟩
      · rcases r5 w hw with hw1 | ⟨hw2, hw3⟩
        · rcases List.mem_cons.mp hw1 with rfl | hw'
          · exact Or.inr ⟨by omega, by rw [hqbit_1, hdist10]; omega⟩
          · exact Or.inl hw'
        · exact Or.inr ⟨le_trans ha_qbit hw2, by rw [hdist10]; omega⟩
      · rcases r6 w hw with hw1 | ⟨hw2, hw3⟩
        · exact Or.inr ⟨le_trans hsub_s_ge (hm.2.2.2.1 w hw1).1, by
            have := (hm.2.2.2.1 w hw1).2; rw [hdist10]; omega⟩
        · exact Or.inr ⟨le_trans ha_qbit hw2, by rw [hdist10]; omega⟩
      · rcases r7 g hg with hg1 | ⟨g1, g2, g3, g4⟩
        · rw [hqbit_g] at hg1
          rcases List.mem_cons.mp hg1 with rfl | hg2
          · exact Or.inr ⟨by norm_num [rgX], Or.inl (by simp only [rgX]; rw [hdist10]; omega),
              Or.inr (by simp [rgX, hb0]), Or.inr (by simp [rgX, hb0])⟩
          · rcases List.mem_cons.mp hg2 with rfl | hg3
            · exact Or.inr ⟨by norm_num [rgCnot], Or.inl (by simp only [rgCnot]; rw [hdist10]; omega),
                Or.inl (by simp only [rgCnot]; rw [hdist10]; omega), Or.inr (by simp [rgCnot, hb0])⟩
            · rcases hm.2.2.2.2 g hg3 with hrem_g | ⟨h1, h2, h3, h4⟩
              · rcases hsub.2.2.2.2.2 g hrem_g with hsub_g | ⟨k1, k2, k3, k4⟩
                · exact Or.inl hsub_g
                · exact Or.inr ⟨k1,
                    by rcases k2 with k2 | k2 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr k2],
                    by rcases k3 with k3 | k3 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr k3],
                    by rcases k4 with k4 | k4 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr k4]⟩
              · exact Or.inr ⟨h1,
                  by rcases h2 with h2 | h2 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr h2],
                  by rcases h3 with h3 | h3 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr h3],
                  by rcases h4 with h4 | h4 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr h4]⟩
        · exact Or.inr ⟨g1,
            by rcases g2 with g2 | g2 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr g2],
            by rcases g3 with g3 | g3 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr g3],
            by rcases g4 with g4 | g4 <;> [exact Or.inl (by rw [hdist10]; omega); exact Or.inr g4]⟩

noncomputable def divModFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := (ℕ × List ℕ) × ((List ℕ × List ℕ) × BState))))
      (enc (α := (ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)))
      (fun x : List ℕ × ((ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)) =>
        x.1.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) x.2) := by
  refine PolyProgram.listFold divModFold_step_poly.program 0 (2000 * X ^ 3 + 6000 * X ^ 2 + 4000 * X + 500)
    (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le Nat.bits as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have has_bits : ∀ x ∈ pre, x.bits.length ≤ L := fun x hx => by
    have hmem : x ∈ as := by rw [he]; exact List.mem_append.mpr (Or.inl hx)
    exact (enc_list_nat_member_bits hmem).trans (by simp [L, enc, Coding.encode, encodePair_length]; omega)
  have hacc_len : (encodePair (encodePair Nat.bits (encodeList Nat.bits))
      (encodePair (encodePair (encodeList Nat.bits) (encodeList Nat.bits))
        (encodePair Nat.bits (encodeList (enc (α := RGate))))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have hz0_bits : acc.1.1.bits.length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hn_enc : (encodeList Nat.bits acc.1.2).length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hq0_enc : (encodeList Nat.bits acc.2.1.1).length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hr0_enc : (encodeList Nat.bits acc.2.1.2).length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hs0_bits : acc.2.2.1.bits.length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have ha2_enc : (encodeList (enc (α := RGate)) acc.2.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hn_len : acc.1.2.length ≤ L := (EncodedList.length_le Nat.bits acc.1.2).trans hn_enc
  have hq0_len : acc.2.1.1.length ≤ L := (EncodedList.length_le Nat.bits acc.2.1.1).trans hq0_enc
  have hr0_len : acc.2.1.2.length ≤ L := (EncodedList.length_le Nat.bits acc.2.1.2).trans hr0_enc
  have ha2_len : acc.2.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2.2).trans ha2_enc
  have hn_bits : ∀ y ∈ acc.1.2, y.bits.length ≤ L := fun y hy => (enc_list_nat_member_bits hy).trans hn_enc
  have hq0_bits : ∀ y ∈ acc.2.1.1, y.bits.length ≤ L := fun y hy => (enc_list_nat_member_bits hy).trans hq0_enc
  have hr0_bits : ∀ y ∈ acc.2.1.2, y.bits.length ≤ L := fun y hy => (enc_list_nat_member_bits hy).trans hr0_enc
  set M := L + 1
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ :=
    divModFold_inv L acc.1.1 acc.1.2 pre acc.2 hz0_bits hn_len hn_bits has_bits hr0_len
      (fun w hw => Or.inl (hr0_bits w hw))
  have hacc_eta : (acc.1, acc.2) = acc := Prod.mk.eta
  have h1_eta : (acc.1.1, acc.1.2) = acc.1 := Prod.mk.eta
  rw [h1_eta, hacc_eta] at r0 r1 r2 r3 r4 r5 r6 r7
  set res := pre.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) acc
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have hL1 : 1 ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have hM_bits : M.bits.length ≤ L + 1 :=
    (NatBinary.add_length L 1).trans (by
      have h1 : (1 : ℕ).bits.length = 1 := rfl
      have hLn : L.bits.length ≤ L := bits_len_le_self L
      omega)
  have hmul_bits : (10 * M * pre.length).bits.length ≤ 2 * L + 5 := by
    have h10 : (10 : ℕ).bits.length = 4 := rfl
    have hm1 := NatBinary.mul_length 10 M
    have hm2 := NatBinary.mul_length (10 * M) pre.length
    omega
  have hmax_bits : ∀ w, w < acc.2.2.1 + 10 * M * pre.length → w.bits.length ≤ 2 * L + 6 := fun w hw =>
    (NatBinary.length_mono hw.le).trans ((NatBinary.add_length acc.2.2.1 (10 * M * pre.length)).trans (by omega))
  have hrq_enc : (encodeList Nat.bits res.2.1.1).length ≤ (2 * L) * (2 * (2 * L + 6) + 1) := by
    refine (enc_list_nat_le res.2.1.1 (2 * L + 6) (fun w hw => ?_)).trans
      (Nat.mul_le_mul_right _ (by omega))
    rcases r5 w hw with hw1 | ⟨_, hw2⟩
    · exact (hq0_bits w hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hrr_enc : (encodeList Nat.bits res.2.1.2).length ≤ L * (2 * (2 * L + 6) + 1) := by
    refine (enc_list_nat_le res.2.1.2 (2 * L + 6) (fun w hw => ?_)).trans
      (Nat.mul_le_mul_right _ r3)
    rcases r6 w hw with hw1 | ⟨_, hw2⟩
    · exact (hr0_bits w hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hrg_len : ∀ g ∈ res.2.2.2, (enc g).length ≤ 5 * (2 * L + 6) + 10 := fun g hg => by
    rcases r7 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · have ga : g.2.1.bits.length ≤ 2 * L + 6 := by rcases g2 with h | h <;> [exact hmax_bits _ h; omega]
      have gb : g.2.2.1.bits.length ≤ 2 * L + 6 := by rcases g3 with h | h <;> [exact hmax_bits _ h; omega]
      have gc : g.2.2.2.bits.length ≤ 2 * L + 6 := by rcases g4 with h | h <;> [exact hmax_bits _ h; omega]
      exact enc_rgate_le g (2 * L + 6) g1 ga gb gc
  have hr222_enc : (encodeList (enc (α := RGate)) res.2.2.2).length ≤
      (L + 16 * (L + 1) * L) * (2 * (5 * (2 * L + 6) + 10) + 1) := by
    refine (EncodedList.length_bound (enc (α := RGate)) res.2.2.2 (5 * (2 * L + 6) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ ?_)
    exact r4.trans (Nat.add_le_add ha2_len (Nat.mul_le_mul (Nat.mul_le_mul_left 16 (le_refl _)) hpre_le))
  have hr221_bits : res.2.2.1.bits.length ≤ 2 * L + 6 :=
    (NatBinary.length_mono r1).trans ((NatBinary.add_length acc.2.2.1 (10 * M * pre.length)).trans (by omega))
  have hr1_enc : (encodePair Nat.bits (encodeList Nat.bits) res.1).length ≤ L := by
    rw [r0]; simp only [encodePair_length] at hacc_len ⊢; omega
  have hr1_len' := hr1_enc
  simp only [encodePair_length] at hr1_len'
  change (encodePair (encodePair Nat.bits (encodeList Nat.bits))
      (encodePair (encodePair (encodeList Nat.bits) (encodeList Nat.bits))
        (encodePair Nat.bits (encodeList (enc (α := RGate))))) res).length ≤
      (2000 * X ^ 3 + 6000 * X ^ 2 + 4000 * X + 500).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

private lemma map_const_eq_replicate {β : Type*} (xs : List β) (z : ℕ) :
    xs.map (fun _ => z) = List.replicate xs.length z := by
  simp [List.map_const']

private lemma foldl_with_ctx2 {α₁ α₂ β S : Type*} (step : α₁ → α₂ → S → β → S)
    (a₁ : α₁) (a₂ : α₂) (xs : List β) (s : S) :
    xs.foldl (step a₁ a₂) s = (xs.foldl (fun p b => (p.1, step p.1.1 p.1.2 p.2 b)) ((a₁, a₂), s)).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; exact ih _

@[fun_prop] theorem divModFold_poly :
    Poly (fun x : List ℕ × ((ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)) =>
      x.1.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) x.2) :=
  ⟨divModFoldProg⟩

@[fun_prop] theorem divModFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → (ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) (init x)) :=
  Poly.comp (f := fun p : List ℕ × ((ℕ × List ℕ) × ((List ℕ × List ℕ) × BState)) =>
      p.1.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) p.2)
    divModFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem divModConstBits_poly :
    Poly (fun x : List ℕ × (List Bool × BState) => divModConstBits x.1 x.2.1 x.2.2) := by
  have h : (fun x : List ℕ × (List Bool × BState) => divModConstBits x.1 x.2.1 x.2.2) =
      fun x =>
        let cz := constBit false x.2.2
        let z0 := cz.1
        let nConst := constBits x.2.1 cz.2
        let nExt := nConst.1 ++ [z0]
        let rem0 := x.2.1.map (fun _ => z0)
        (x.1.reverse.foldl (fun p b => (p.1, divModStep p.1.1 p.1.2 p.2 b)) ((z0, nExt), (([], rem0), nConst.2))).2 := by
    funext x
    unfold divModConstBits
    simp_rw [map_const_eq_replicate, foldl_with_ctx2]
  rw [h]; fun_prop
attribute [local irreducible] divModConstBits
@[fun_prop] theorem divModConstBits_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {nBits : α → List Bool} {st : α → BState}
    (hxs : Poly xs) (hn : Poly nBits) (hst : Poly st) :
    Poly (fun x => divModConstBits (xs x) (nBits x) (st x)) :=
  Poly.comp (f := fun p : List ℕ × (List Bool × BState) => divModConstBits p.1 p.2.1 p.2.2)
    divModConstBits_poly (Poly.pair hxs (Poly.pair hn hst))
private lemma mulBitsStep_unfold (z0 : ℕ) (ysPad : List ℕ) (acc : List ℕ × BState) (x : ℕ) :
    mulBitsStep z0 ysPad acc x =
      let L := ysPad.length
      let shifted := z0 :: acc.1.take (L - 1)
      let added := addBitsAux shifted ysPad z0 acc.2
      muxBits x added.1.1 shifted added.2 := rfl

@[fun_prop] theorem mulBitsStep_poly :
    Poly (fun x : (ℕ × List ℕ) × ((List ℕ × BState) × ℕ) => mulBitsStep x.1.1 x.1.2 x.2.1 x.2.2) := by
  unfold mulBitsStep; fun_prop
attribute [local irreducible] mulBitsStep

noncomputable def mulBitsFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := (ℕ × List ℕ) × (List ℕ × BState))))
      (enc (α := (ℕ × List ℕ) × (List ℕ × BState)))
      (fun x : List ℕ × ((ℕ × List ℕ) × (List ℕ × BState)) =>
        x.1.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) x.2) := by
  have hstep : Poly (fun x : ((ℕ × List ℕ) × (List ℕ × BState)) × ℕ =>
      (x.1.1, mulBitsStep x.1.1.1 x.1.1.2 x.1.2 x.2)) :=
    Poly.pair (Poly.comp Poly.fst Poly.fst)
      (Poly.comp (f := fun p : (ℕ × List ℕ) × ((List ℕ × BState) × ℕ) => mulBitsStep p.1.1 p.1.2 p.2.1 p.2.2)
        mulBitsStep_poly (Poly.pair (Poly.pair (Poly.comp Poly.fst (Poly.comp Poly.fst Poly.fst))
          (Poly.comp Poly.snd (Poly.comp Poly.fst Poly.fst)))
          (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd)))
  refine PolyProgram.listFold hstep.program 0 (1000 * X ^ 3 + 4000 * X ^ 2 + 2000 * X + 500)
    (fun as acc pre _ he => ?_)
  set L := (enc (as, acc)).length
  have hpre_le : pre.length ≤ L := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans ((EncodedList.length_le Nat.bits as).trans (by
      simp only [L, enc, Coding.encode, encodePair_length]; omega))
  have has_bits : ∀ x ∈ pre, x.bits.length ≤ L := fun x hx => by
    have hmem : x ∈ as := by rw [he]; exact List.mem_append.mpr (Or.inl hx)
    exact (enc_list_nat_member_bits hmem).trans (by simp [L, enc, Coding.encode, encodePair_length]; omega)
  have hacc_len : (encodePair (encodePair Nat.bits (encodeList Nat.bits))
      (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate))))) acc).length ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have hz0_bits : acc.1.1.bits.length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hyp_enc : (encodeList Nat.bits acc.1.2).length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have ha1_enc : (encodeList Nat.bits acc.2.1).length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have hs0_bits : acc.2.2.1.bits.length ≤ L := by simp only [encodePair_length] at hacc_len; omega
  have ha2_enc : (encodeList (enc (α := RGate)) acc.2.2.2).length ≤ L := by
    simp only [encodePair_length] at hacc_len; omega
  have hyp_len : acc.1.2.length ≤ L := (EncodedList.length_le Nat.bits acc.1.2).trans hyp_enc
  have ha1_len : acc.2.1.length ≤ L := (EncodedList.length_le Nat.bits acc.2.1).trans ha1_enc
  have ha2_len : acc.2.2.2.length ≤ L := (EncodedList.length_le (enc (α := RGate)) acc.2.2.2).trans ha2_enc
  have hyp_bits : ∀ y ∈ acc.1.2, y.bits.length ≤ L := fun y hy => (enc_list_nat_member_bits hy).trans hyp_enc
  have ha1_bits : ∀ w ∈ acc.2.1, w.bits.length ≤ L := fun w hw => (enc_list_nat_member_bits hw).trans ha1_enc
  set M := acc.1.2.length + 1
  have hM_le : M ≤ L + 1 := by omega
  have hinv : ∀ (ls : List ℕ) (a : List ℕ × BState),
      (∀ x ∈ ls, x.bits.length ≤ L) →
      (∀ w ∈ a.1, w.bits.length ≤ L ∨ w < a.2.1) →
      let r := ls.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) (acc.1, a)
      r.1 = acc.1 ∧
      r.2.2.1 ≤ a.2.1 + 8 * M * ls.length ∧
      r.2.1.length ≤ max a.1.length M ∧
      r.2.2.2.length ≤ a.2.2.length + 13 * M * ls.length ∧
      (∀ w ∈ r.2.1, w ∈ a.1 ∨ (a.2.1 ≤ w ∧ w < a.2.1 + 8 * M * ls.length)) ∧
      (∀ g ∈ r.2.2.2, g ∈ a.2.2 ∨
        (g.1 ≤ 4 ∧
         (g.2.1 < a.2.1 + 8 * M * ls.length ∨ g.2.1.bits.length ≤ L) ∧
         (g.2.2.1 < a.2.1 + 8 * M * ls.length ∨ g.2.2.1.bits.length ≤ L) ∧
         (g.2.2.2 < a.2.1 + 8 * M * ls.length ∨ g.2.2.2.bits.length ≤ L))) := by
    intro ls
    induction ls with
    | nil =>
        intro a _ _
        simp only [List.foldl_nil, List.length_nil]
        exact ⟨trivial, by omega, le_max_left _ _, by omega, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
    | cons x ls ih =>
        intro a hls ha1
        simp only [List.foldl_cons, List.length_cons]
        have hx : x.bits.length ≤ L := hls x List.mem_cons_self
        set shifted := acc.1.1 :: a.1.take (acc.1.2.length - 1)
        have hsh_len : shifted.length ≤ M := by
          simp only [shifted, M, List.length_cons]
          have := List.length_take_le (acc.1.2.length - 1) a.1
          omega
        have hsh_mem : ∀ w ∈ shifted, w.bits.length ≤ L ∨ w < a.2.1 := fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Or.inl hz0_bits
          · exact ha1 w (List.mem_of_mem_take hw')
        have hadd := addBitsAux_bound_any shifted acc.1.2 acc.1.1 a.2 L hsh_mem
          (fun y hy => Or.inl (hyp_bits y hy)) (Or.inl hz0_bits)
        dsimp only at hadd
        set added := addBitsAux shifted acc.1.2 acc.1.1 a.2
        have hadd_s_eq : added.2.1 = a.2.1 + 5 * shifted.length := hadd.2.1
        have hadd_s_ge : a.2.1 ≤ added.2.1 := by omega
        have hsh_add : ∀ w ∈ shifted, w.bits.length ≤ L ∨ w < added.2.1 := fun w hw => by
          rcases hsh_mem w hw with h | h <;> [exact Or.inl h; exact Or.inr (lt_of_lt_of_le h hadd_s_ge)]
        have hadd_w : ∀ w ∈ added.1.1, w.bits.length ≤ L ∨ w < added.2.1 := fun w hw =>
          Or.inr ((hadd.2.2.2.1 w hw).2.trans_le hadd_s_eq.symm.le)
        have hm := muxBits_bound_any x added.1.1 shifted added.2 L
          (Or.inl hx) hadd_w hsh_add
        dsimp only at hm
        set muxed := muxBits x added.1.1 shifted added.2
        have hm_s_ge : added.2.1 ≤ muxed.2.1 := by omega
        have ha_mux : a.2.1 ≤ muxed.2.1 := le_trans hadd_s_ge hm_s_ge
        have hstep_s : muxed.2.1 ≤ a.2.1 + 8 * M := by
          have : added.1.1.length ≤ M := hadd.1.trans_le hsh_len
          omega
        have hstep_len : muxed.1.length ≤ M := by
          rw [hm.1, hadd.1]; exact hsh_len
        have hstep_g : muxed.2.2.length ≤ a.2.2.length + 13 * M := by
          have : added.1.1.length ≤ M := hadd.1.trans_le hsh_len
          omega
        have hstep_w : ∀ w ∈ muxed.1, w.bits.length ≤ L ∨ w < muxed.2.1 := fun w hw =>
          Or.inr (by have := (hm.2.2.2.1 w hw).2; omega)
        obtain ⟨r0, r1, r2, r3, r4, r5⟩ := ih muxed
          (fun z hz => hls z (List.mem_cons_of_mem _ hz)) hstep_w
        have hmx : mulBitsStep acc.1.1 acc.1.2 a x = muxed :=
          mulBitsStep_unfold acc.1.1 acc.1.2 a x
        simp_rw [hmx]
        have hdist8 : 8 * M * (ls.length + 1) = 8 * M + 8 * M * ls.length := by ring
        have hdist13 : 13 * M * (ls.length + 1) = 13 * M + 13 * M * ls.length := by ring
        refine ⟨r0, by omega, by omega, by omega, fun w hw => ?_, fun g hg => ?_⟩
        · rcases r4 w hw with hw1 | ⟨hw2, hw3⟩
          · exact Or.inr ⟨le_trans hadd_s_ge (hm.2.2.2.1 w hw1).1, by
              have := (hm.2.2.2.1 w hw1).2; rw [hdist8]; omega⟩
          · exact Or.inr ⟨le_trans ha_mux hw2, by rw [hdist8]; omega⟩
        · rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
          · rcases hm.2.2.2.2 g hg1 with ha_g | ⟨h1, h2, h3, h4⟩
            · rcases hadd.2.2.2.2.2 g ha_g with ha0 | ⟨k1, k2, k3, k4⟩
              · exact Or.inl ha0
              · exact Or.inr ⟨k1,
                  by rcases k2 with k2 | k2 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr k2],
                  by rcases k3 with k3 | k3 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr k3],
                  by rcases k4 with k4 | k4 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr k4]⟩
            · exact Or.inr ⟨h1,
                by rcases h2 with h2 | h2 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr h2],
                by rcases h3 with h3 | h3 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr h3],
                by rcases h4 with h4 | h4 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr h4]⟩
          · exact Or.inr ⟨g1,
              by rcases g2 with g2 | g2 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr g2],
              by rcases g3 with g3 | g3 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr g3],
              by rcases g4 with g4 | g4 <;> [exact Or.inl (by rw [hdist8]; omega); exact Or.inr g4]⟩
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := hinv pre acc.2 has_bits (fun w hw => Or.inl (ha1_bits w hw))
  have hacc_eta : (acc.1, acc.2) = acc := Prod.mk.eta
  rw [hacc_eta] at r0 r1 r2 r3 r4 r5
  set res := pre.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) acc
  have hpre_bits : pre.length.bits.length ≤ L := (bits_len_le_self pre.length).trans hpre_le
  have hL1 : 1 ≤ L := by
    simp only [L, enc, Coding.encode, encodePair_length]; omega
  have hM_bits : M.bits.length ≤ L + 1 :=
    (NatBinary.length_mono hM_le).trans
      ((NatBinary.add_length L 1).trans (by
        have h1 : (1 : ℕ).bits.length = 1 := rfl
        have hLn : L.bits.length ≤ L := bits_len_le_self L
        omega))
  have hmul_bits : (8 * M * pre.length).bits.length ≤ 2 * L + 5 := by
    have h8 : (8 : ℕ).bits.length = 4 := rfl
    have hm1 := NatBinary.mul_length 8 M
    have hm2 := NatBinary.mul_length (8 * M) pre.length
    omega
  have hmax_bits : ∀ w, w < acc.2.2.1 + 8 * M * pre.length → w.bits.length ≤ 2 * L + 6 := fun w hw =>
    (NatBinary.length_mono hw.le).trans ((NatBinary.add_length acc.2.2.1 (8 * M * pre.length)).trans (by omega))
  have hr21_enc : (encodeList Nat.bits res.2.1).length ≤ (2 * L + 1) * (2 * (2 * L + 6) + 1) := by
    refine (enc_list_nat_le res.2.1 (2 * L + 6) (fun w hw => ?_)).trans
      (Nat.mul_le_mul_right _ (by omega))
    rcases r4 w hw with hw1 | ⟨_, hw2⟩
    · exact (ha1_bits w hw1).trans (by omega)
    · exact hmax_bits w hw2
  have hrg_len : ∀ g ∈ res.2.2.2, (enc g).length ≤ 5 * (2 * L + 6) + 10 := fun g hg => by
    rcases r5 g hg with hg1 | ⟨g1, g2, g3, g4⟩
    · exact (enc_list_rgate_member hg1).trans (by omega)
    · have ga : g.2.1.bits.length ≤ 2 * L + 6 := by rcases g2 with h | h <;> [exact hmax_bits _ h; omega]
      have gb : g.2.2.1.bits.length ≤ 2 * L + 6 := by rcases g3 with h | h <;> [exact hmax_bits _ h; omega]
      have gc : g.2.2.2.bits.length ≤ 2 * L + 6 := by rcases g4 with h | h <;> [exact hmax_bits _ h; omega]
      exact enc_rgate_le g (2 * L + 6) g1 ga gb gc
  have hr222_enc : (encodeList (enc (α := RGate)) res.2.2.2).length ≤
      (L + 13 * (L + 1) * L) * (2 * (5 * (2 * L + 6) + 10) + 1) := by
    refine (EncodedList.length_bound (enc (α := RGate)) res.2.2.2 (5 * (2 * L + 6) + 10) hrg_len).trans
      (Nat.mul_le_mul_right _ ?_)
    exact r3.trans (Nat.add_le_add ha2_len (Nat.mul_le_mul (Nat.mul_le_mul_left 13 hM_le) hpre_le))
  have hr221_bits : res.2.2.1.bits.length ≤ 2 * L + 6 :=
    (NatBinary.length_mono r1).trans ((NatBinary.add_length acc.2.2.1 (8 * M * pre.length)).trans (by omega))
  have hr1_enc : (encodePair Nat.bits (encodeList Nat.bits) res.1).length ≤ L := by
    rw [r0]; simp only [encodePair_length] at hacc_len ⊢; omega
  have hr1_len' := hr1_enc
  simp only [encodePair_length] at hr1_len'
  change (encodePair (encodePair Nat.bits (encodeList Nat.bits))
      (encodePair (encodeList Nat.bits) (encodePair Nat.bits (encodeList (enc (α := RGate))))) res).length ≤
      (1000 * X ^ 3 + 4000 * X ^ 2 + 2000 * X + 500).eval L
  simp only [encodePair_length, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
  nlinarith

@[fun_prop] theorem mulBitsFold_poly :
    Poly (fun x : List ℕ × ((ℕ × List ℕ) × (List ℕ × BState)) =>
      x.1.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) x.2) :=
  ⟨mulBitsFoldProg⟩

@[fun_prop] theorem mulBitsFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → (ℕ × List ℕ) × (List ℕ × BState)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) (init x)) :=
  Poly.comp (f := fun p : List ℕ × ((ℕ × List ℕ) × (List ℕ × BState)) =>
      p.1.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) p.2)
    mulBitsFold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem mulBits_poly :
    Poly (fun x : List ℕ × (List ℕ × BState) => mulBits x.1 x.2.1 x.2.2) := by
  have h : (fun x : List ℕ × (List ℕ × BState) => mulBits x.1 x.2.1 x.2.2) =
      fun x =>
        if x.1.isEmpty then
          let cz := constBit false x.2.2
          (x.2.1.map (fun _ => cz.1), cz.2)
        else
          let cz := constBit false x.2.2
          let z0 := cz.1
          let ysPad := x.2.1 ++ x.1.map (fun _ => z0)
          let acc0 := ysPad.map (fun _ => z0)
          (x.1.reverse.foldl (fun p b => (p.1, mulBitsStep p.1.1 p.1.2 p.2 b)) ((z0, ysPad), (acc0, cz.2))).2 := by
    funext x
    unfold mulBits
    cases hx : x.1 with
    | nil => simp
    | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        simp_rw [map_const_eq_replicate]
        exact foldl_with_ctx2 mulBitsStep _ _ _ _
  rw [h]; fun_prop
attribute [local irreducible] mulBits
@[fun_prop] theorem mulBits_poly_comp {α : Type} [Coding α] {xs ys : α → List ℕ} {st : α → BState}
    (hxs : Poly xs) (hys : Poly ys) (hst : Poly st) :
    Poly (fun x => mulBits (xs x) (ys x) (st x)) :=
  Poly.comp (f := fun p : List ℕ × (List ℕ × BState) => mulBits p.1 p.2.1 p.2.2)
    mulBits_poly (Poly.pair hxs (Poly.pair hys hst))

def swapPairsRawP (xs ys : List ℕ) : List RGate :=
  (xs.zip ys).flatMap (fun p => swapPairGates p.1 p.2)

lemma swapPairsRawP_eq (xs ys : List ℕ) : swapPairsRawP xs ys = swapPairsRaw xs ys := by
  unfold swapPairsRawP swapPairsRaw
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys => simp [List.zip_cons_cons, List.flatMap_cons, ih ys]

@[fun_prop] theorem swapPairsRawP_poly :
    Poly (fun x : List ℕ × List ℕ => swapPairsRawP x.1 x.2) := by
  unfold swapPairsRawP swapPairGates; fun_prop
attribute [irreducible] swapPairsRawP
@[fun_prop] theorem swapPairsRawP_poly_comp {α : Type} [Coding α] {xs ys : α → List ℕ}
    (hxs : Poly xs) (hys : Poly ys) : Poly (fun x => swapPairsRawP (xs x) (ys x)) :=
  Poly.comp (f := fun p : List ℕ × List ℕ => swapPairsRawP p.1 p.2) swapPairsRawP_poly (Poly.pair hxs hys)

def bennettTmpP (inWires : List ℕ) (m : ℕ) : List ℕ :=
  (List.range inWires.length).map (· + m)

@[fun_prop] theorem bennettTmpP_poly :
    Poly (fun x : List ℕ × ℕ => bennettTmpP x.1 x.2) := by
  have hr : Poly (fun x : List ℕ × ℕ => List.range x.1.length) :=
    Poly.comp (f := fun xs : List ℕ => List.range xs.length) Poly.list_indices Poly.fst
  unfold bennettTmpP
  exact Poly.list_map (f := fun (x : List ℕ × ℕ) (w : ℕ) => w + x.2) (by fun_prop) hr
attribute [irreducible] bennettTmpP
@[fun_prop] theorem bennettTmpP_poly_comp {α : Type} [Coding α]
    {inWires : α → List ℕ} {m : α → ℕ} (hi : Poly inWires) (hm : Poly m) :
    Poly (fun x => bennettTmpP (inWires x) (m x)) :=
  Poly.comp (f := fun p : List ℕ × ℕ => bennettTmpP p.1 p.2) bennettTmpP_poly (Poly.pair hi hm)

def bennettCircuitP (inWires gsF_out : List ℕ) (gsF : List RGate)
    (gsFinv_out : List ℕ) (gsFinv : List RGate) (m : ℕ) : List RGate :=
  let tmp := bennettTmpP inWires m
  (gsF ++ (gsF_out.zip tmp).map (fun p => rgCnot p.1 p.2) ++ gsF.reverse) ++
  swapPairsRawP inWires tmp ++
  (gsFinv ++ (gsFinv_out.zip tmp).map (fun p => rgCnot p.1 p.2) ++ gsFinv.reverse)

lemma bennettCircuitP_eq (inWires gsF_out : List ℕ) (gsF : List RGate)
    (gsFinv_out : List ℕ) (gsFinv : List RGate) (m : ℕ) :
    bennettCircuitP inWires gsF_out gsF gsFinv_out gsFinv m =
      bennettCircuit inWires gsF_out gsF gsFinv_out gsFinv m := by
  unfold bennettCircuitP bennettCircuit bennettTmpP
  dsimp only
  rw [swapPairsRawP_eq]
  have hz : ∀ (a b : List ℕ), (a.zip b).map (fun p => rgCnot p.1 p.2) = List.zipWith rgCnot a b := by
    intro a; induction a with
    | nil => intro b; simp
    | cons x xs ih => intro b; cases b <;> simp [List.zip_cons_cons, ih]
  rw [hz, hz]

@[fun_prop] theorem bennettCircuitP_poly :
    Poly (fun x : List ℕ × (List ℕ × (List RGate × (List ℕ × (List RGate × ℕ)))) =>
      bennettCircuitP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  unfold bennettCircuitP; fun_prop
attribute [irreducible] bennettCircuitP
@[fun_prop] theorem bennettCircuitP_poly_comp {α : Type} [Coding α]
    {inWires gsF_out : α → List ℕ} {gsF : α → List RGate}
    {gsFinv_out : α → List ℕ} {gsFinv : α → List RGate} {m : α → ℕ}
    (hi : Poly inWires) (ho1 : Poly gsF_out) (hg1 : Poly gsF)
    (ho2 : Poly gsFinv_out) (hg2 : Poly gsFinv) (hm : Poly m) :
    Poly (fun x => bennettCircuitP (inWires x) (gsF_out x) (gsF x) (gsFinv_out x) (gsFinv x) (m x)) :=
  Poly.comp (f := fun p : List ℕ × (List ℕ × (List RGate × (List ℕ × (List RGate × ℕ)))) =>
      bennettCircuitP p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    bennettCircuitP_poly (Poly.pair hi (Poly.pair ho1 (Poly.pair hg1 (Poly.pair ho2 (Poly.pair hg2 hm)))))

end Part5_CircPoly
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

def wire3Idx (a b c w : ℕ) : ℕ :=
  if w = 0 then a else if w = 1 then b else c

@[fun_prop] theorem wire3Idx_poly :
    Poly (fun x : ℕ × (ℕ × (ℕ × ℕ)) => wire3Idx x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold wire3Idx; fun_prop
attribute [irreducible] wire3Idx
@[fun_prop] theorem wire3Idx_poly_comp {α : Type} [Coding α]
    {a b c w : α → ℕ} (ha : Poly a) (hb : Poly b) (hc : Poly c) (hw : Poly w) :
    Poly (fun x => wire3Idx (a x) (b x) (c x) (w x)) :=
  Poly.comp (f := fun p : ℕ × (ℕ × (ℕ × ℕ)) => wire3Idx p.1 p.2.1 p.2.2.1 p.2.2.2)
    wire3Idx_poly (Poly.pair ha (Poly.pair hb (Poly.pair hc hw)))

def ccx3Template : List RawInstr := ccx3.map rawOfInstr

def ccx3RawP (a b c : ℕ) : List RawInstr :=
  ccx3Template.map (fun g =>
    if g.1 ≤ 3 then (g.1, wire3Idx a b c g.2.1, 0)
    else (g.1, wire3Idx a b c g.2.1, wire3Idx a b c g.2.2))

@[fun_prop] theorem ccx3RawP_poly :
    Poly (fun x : ℕ × (ℕ × ℕ) => ccx3RawP x.1 x.2.1 x.2.2) := by
  unfold ccx3RawP
  exact Poly.list_map
    (f := fun (x : ℕ × (ℕ × ℕ)) (g : RawInstr) =>
      if g.1 ≤ 3 then (g.1, wire3Idx x.1 x.2.1 x.2.2 g.2.1, 0)
      else (g.1, wire3Idx x.1 x.2.1 x.2.2 g.2.1, wire3Idx x.1 x.2.1 x.2.2 g.2.2))
    (by fun_prop) (by fun_prop : Poly (fun _ : ℕ × (ℕ × ℕ) => ccx3Template))

lemma ccx3RawP_eq {n : ℕ} (c1 c2 t : Fin n) (h12 : c1 ≠ c2) (h1t : c1 ≠ t) (h2t : c2 ≠ t) :
    (mapCirc (wire3 c1 c2 t h12 h1t h2t) ccx3).map rawOfInstr = ccx3RawP c1.val c2.val t.val := by
  have hw3 : ∀ i : Fin 3, (wire3 c1 c2 t h12 h1t h2t i).val = wire3Idx c1.val c2.val t.val i.val := by
    intro i
    fin_cases i
    · simp only [wire3Idx]; exact rfl
    · simp only [wire3Idx]; exact rfl
    · simp only [wire3Idx]; exact rfl
  have hgen : ∀ (cs : List (Instr 3)),
      (mapCirc (wire3 c1 c2 t h12 h1t h2t) cs).map rawOfInstr =
      (cs.map rawOfInstr).map (fun g =>
        if g.1 ≤ 3 then (g.1, wire3Idx c1.val c2.val t.val g.2.1, 0)
        else (g.1, wire3Idx c1.val c2.val t.val g.2.1, wire3Idx c1.val c2.val t.val g.2.2)) := by
    intro cs
    induction cs with
    | nil => rfl
    | cons ι cs ih =>
        simp only [mapCirc, List.map_cons, ih]
        congr 1
        cases ι with
        | h i => simp [rawOfInstr, mapInstr, hw3]
        | s i => simp [rawOfInstr, mapInstr, hw3]
        | t i => simp [rawOfInstr, mapInstr, hw3]
        | x i => simp [rawOfInstr, mapInstr, hw3]
        | cnot i j _ => simp [rawOfInstr, mapInstr, hw3]
  exact hgen ccx3

attribute [irreducible] ccx3RawP
@[fun_prop] theorem ccx3RawP_poly_comp {α : Type} [Coding α]
    {a b c : α → ℕ} (ha : Poly a) (hb : Poly b) (hc : Poly c) :
    Poly (fun x => ccx3RawP (a x) (b x) (c x)) :=
  Poly.comp (f := fun p : ℕ × (ℕ × ℕ) => ccx3RawP p.1 p.2.1 p.2.2) ccx3RawP_poly (Poly.pair ha (Poly.pair hb hc))

def rgToRawP (n : ℕ) (g : RGate) : List RawInstr :=
  if g.1 = 0 then
    if decide (g.2.1 < n) then [(3, g.2.1, 0)] else []
  else if g.1 = 1 then
    if decide (g.2.1 < n) && decide (g.2.2.1 < n) && !(decide (g.2.1 = g.2.2.1)) then
      [(4, g.2.1, g.2.2.1)]
    else []
  else if g.1 = 2 then
    if decide (g.2.1 < n) && decide (g.2.2.1 < n) && decide (g.2.2.2 < n) &&
        !(decide (g.2.1 = g.2.2.1)) && !(decide (g.2.1 = g.2.2.2)) && !(decide (g.2.2.1 = g.2.2.2)) then
      ccx3RawP g.2.1 g.2.2.1 g.2.2.2
    else []
  else []

@[fun_prop] theorem rgToRawP_poly :
    Poly (fun x : ℕ × RGate => rgToRawP x.1 x.2) := by
  unfold rgToRawP; fun_prop

lemma rgToRawP_eq (n : ℕ) (g : RGate) :
    (RGate.toInstr n g).map rawOfInstr = rgToRawP n g := by
  unfold RGate.toInstr rgToRawP
  by_cases h0 : g.1 = 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    by_cases hi : g.2.1 < n
    · simp [hi, rawOfInstr]
    · simp [hi]
  · by_cases h1 : g.1 = 1
    · simp only [h0, h1, ↓reduceDIte, ↓reduceIte, Nat.one_ne_zero]
      by_cases hij : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.1 ≠ g.2.2.1
      · simp [hij, rawOfInstr]
      · simp only [dif_neg hij, List.map_nil]
        rw [if_neg]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not]; exact fun ⟨⟨a, b⟩, c⟩ => hij ⟨a, b, c⟩
    · by_cases h2 : g.1 = 2
      · simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte, Nat.reduceEqDiff]
        by_cases hijk : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.2.2 < n ∧
            g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2
        · simp only [dif_pos hijk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            decide_eq_false_iff_not]
          rw [if_pos ⟨⟨⟨⟨⟨hijk.1, hijk.2.1⟩, hijk.2.2.1⟩, hijk.2.2.2.1⟩, hijk.2.2.2.2.1⟩, hijk.2.2.2.2.2⟩]
          exact ccx3RawP_eq ⟨g.2.1, hijk.1⟩ ⟨g.2.2.1, hijk.2.1⟩ ⟨g.2.2.2, hijk.2.2.1⟩
            (fun h => hijk.2.2.2.1 (congrArg Fin.val h))
            (fun h => hijk.2.2.2.2.1 (congrArg Fin.val h))
            (fun h => hijk.2.2.2.2.2 (congrArg Fin.val h))
        · simp only [dif_neg hijk, List.map_nil]
          rw [if_neg]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            decide_eq_false_iff_not]
          exact fun ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ => hijk ⟨a, b, c, d, e, f⟩
      · simp [h0, h1, h2]

attribute [irreducible] rgToRawP
@[fun_prop] theorem rgToRawP_poly_comp {α : Type} [Coding α]
    {n : α → ℕ} {g : α → RGate} (hn : Poly n) (hg : Poly g) :
    Poly (fun x => rgToRawP (n x) (g x)) :=
  Poly.comp (f := fun p : ℕ × RGate => rgToRawP p.1 p.2) rgToRawP_poly (Poly.pair hn hg)

def compileRawP (n : ℕ) (gs : List RGate) : List RawInstr :=
  gs.flatMap (rgToRawP n)

@[fun_prop] theorem compileRawP_poly :
    Poly (fun x : ℕ × List RGate => compileRawP x.1 x.2) := by
  unfold compileRawP
  exact Poly.list_flatMap (f := fun (x : ℕ × List RGate) (g : RGate) => rgToRawP x.1 g) (by fun_prop) Poly.snd

lemma compileRawP_eq (n : ℕ) (gs : List RGate) :
    (compileRaw n gs).map rawOfInstr = compileRawP n gs := by
  unfold compileRaw compileRawP
  rw [List.map_flatMap, List.flatMap_congr]
  intro g _
  exact rgToRawP_eq n g

attribute [irreducible] compileRawP
@[fun_prop] theorem compileRawP_poly_comp {α : Type} [Coding α]
    {n : α → ℕ} {gs : α → List RGate} (hn : Poly n) (hgs : Poly gs) :
    Poly (fun x => compileRawP (n x) (gs x)) :=
  Poly.comp (f := fun p : ℕ × List RGate => compileRawP p.1 p.2) compileRawP_poly (Poly.pair hn hgs)

end Part5b

end SortToolbox
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical
namespace SortToolbox
open Engine

abbrev Wires := List ℕ
abbrev Table := List Wires

def Ready (w m : ℕ) (x : Wires) := x.length = w ∧ ∀ i ∈ x, i < m

lemma Ready.mono {w m n : ℕ} {x : Wires} (h : Ready w m x) (hm : m ≤ n) : Ready w n x :=
  ⟨h.1,fun i hi => lt_of_lt_of_le (h.2 i hi) hm⟩

def zeros (cap : List Bool) (z : ℕ) : Wires := cap.map fun _ => z

lemma zeros_ready (cap : List Bool) {z m : ℕ} (hz : z < m) : Ready cap.length m (zeros cap z) := by
  refine ⟨by simp [zeros],?_⟩
  intro i hi; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; exact hz

lemma zeros_value (cap : List Bool) {z : ℕ} (s : ℕ → Bool) (hz : s z = false) :
    bitsVal s (zeros cap z) = 0 := by
  induction cap with
  | nil => rfl
  | cons b bs ih => simp [zeros,List.map_cons,bitsVal,hz] at ih ⊢; exact ih

def allowance (w : ℕ) := 64*(w+1)^2

def WordResult (cap : List Bool) (z : ℕ) (st : BState) (p : Wires × BState)
    (v : (ℕ → Bool) → ℕ) : Prop :=
  Ready cap.length p.2.1 p.1 ∧
  p.2.1 ≤ st.1 + allowance cap.length ∧
  p.2.2.length ≤ st.2.length + allowance cap.length ∧
  BInv st p.2 (fun s t => s z = false → bitsVal t p.1 = v s)

def Lit (cap : List Bool) (n : ℕ) (st : BState) := constBits (natToBools cap n) st

lemma lit_ok (cap : List Bool) (z n : ℕ) (st : BState) :
    WordResult cap z st (Lit cap n st) (fun _ => n % 2^cap.length) := by
  unfold Lit WordResult
  obtain ⟨hl,hm,hi⟩ := constBits_spec (natToBools cap n) st
  obtain ⟨hb,hg⟩ := BState_bound_constBits (natToBools cap n) st
  rw [natToBools_length] at hl hb hg
  refine ⟨⟨hl,hm⟩,?_,?_, BInv_weaken hi fun s t ht _ => ht.trans (boolsVal_natToBools cap n)⟩ <;>
    unfold allowance <;> nlinarith

def Add (x y : Wires) (z : ℕ) (st : BState) : Wires × BState :=
  let a := addBitsAux x y z st
  (a.1.1,a.2)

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

def Mul (cap : List Bool) (x y : Wires) (st : BState) : Wires × BState :=
  let p := mulBits x y st
  (p.1.take cap.length,p.2)

lemma mul_ok (cap : List Bool) (z : ℕ) {st : BState} {x y : Wires}
    (hx : Ready cap.length st.1 x) (hy : Ready cap.length st.1 y) :
    WordResult cap z st (Mul cap x y st) (fun s => (bitsVal s x * bitsVal s y) % 2^cap.length) := by
  obtain ⟨hl,hm,hb,hg,hi⟩ := mulBits_spec x y st hx.2 hy.2
  rw [hx.1,hy.1] at hl hb hg
  refine ⟨⟨by simp [Mul,hl],fun i h => hm i (List.mem_of_mem_take h)⟩,?_,?_,
    BInv_weaken hi fun s t ht _ => (bitsVal_take t _ _).trans (congrArg (· % 2^cap.length) ht)⟩
  · dsimp [Mul,allowance]; nlinarith
  · dsimp [Mul,allowance]; nlinarith

def QuotRem (quo : Bool) (cap : List Bool) (x : Wires) (n : ℕ) (st : BState) : Wires × BState :=
  let p := divModConstBits x (natToBools cap n) st
  (if quo then p.1.1 else p.1.2,p.2)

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

def Cond (x y a b : Wires) (st : BState) : Wires × BState :=
  let p := subLtBits x y st
  muxBits p.1.2 a b p.2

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

def Sub (cap : List Bool) (z : ℕ) (x y : Wires) (st : BState) : Wires × BState :=
  let p := subLtBits x y st
  muxBits p.1.2 (zeros cap z) p.1.1 p.2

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

inductive Parameter
  | num (n : ℕ) | order | split | norm | squareMinusOne
deriving Inhabited

def Parameter.val (q : ℕ) : Parameter → ℕ
  | .num n => n | .order => q | .split => q-1 | .norm => q+1 | .squareMinusOne => q*q-1

inductive Step
  | lit (p : Parameter)
  | add (i j : ℕ) | sub (i j : ℕ) | mul (i j : ℕ)
  | divmod (quo : Bool) (i : ℕ) (p : Parameter)
  | cond (i j a b : ℕ)
deriving Inhabited

def runStep (op : Step) (q : ℕ) (cap : List Bool) (z : ℕ) (t : Table) (st : BState) : Wires × BState :=
  let atW := fun i => t[i]?.getD (zeros cap z)
  match op with
  | .lit p => Lit cap (p.val q) st
  | .add i j => Add (atW i) (atW j) z st
  | .sub i j => Sub cap z (atW i) (atW j) st
  | .mul i j => Mul cap (atW i) (atW j) st
  | .divmod quo i p => QuotRem quo cap (atW i) (p.val q) st
  | .cond i j a b => Cond (atW i) (atW j) (atW a) (atW b) st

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
set_option maxHeartbeats 600000
noncomputable section
open Classical OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace SortToolbox
open Engine

@[fun_prop] lemma param_pt {α : Type} [Coding α] (p : Parameter) {q : α → ℕ} (h : Poly q) :
    Poly (fun a => p.val (q a)) := by cases p <;> unfold Parameter.val <;> fun_prop

@[fun_prop] lemma zeros_pt {α : Type} [Coding α] {cap : α → List Bool} {z : α → ℕ}
    (hc : Poly cap) (hz : Poly z) : Poly (fun a => zeros (cap a) (z a)) := by
  unfold zeros; exact Poly.list_map (Poly.comp hz Poly.fst) hc

lemma lookup_pt {α β : Type} [Coding α] [Coding β] [Inhabited β] {t : α → List β}
    {idx : α → ℕ} {d : α → β} (ht : Poly t) (hi : Poly idx) (hd : Poly d) :
    Poly (fun a => (t a)[idx a]?.getD (d a)) := by
  have h : (fun a => (t a)[idx a]?.getD (d a)) = (fun a =>
    if idx a < (t a).length then (t a)[idx a]?.getD default else d a) := by
    funext a
    by_cases h : idx a < (t a).length
    · simp [h,List.getElem?_eq_getElem h]
    · simp [h,List.getElem?_eq_none (Nat.le_of_not_lt h)]
  rw [h]
  exact Poly.ite_prop (Poly.nat_lt_comp hi (Poly.comp Poly.list_length ht)) (Poly.list_getD_comp default ht hi) hd

@[fun_prop] lemma step_pt {α : Type} [Coding α] (op : Step)
    {q : α → ℕ} {cap : α → List Bool} {z : α → ℕ} {table : α → Table} {st : α → BState}
    (hq : Poly q) (hc : Poly cap) (hz : Poly z) (ht : Poly table) (hs : Poly st) :
    Poly (fun a => runStep op (q a) (cap a) (z a) (table a) (st a)) := by
  have hl (i : ℕ) : Poly (fun a => (table a)[i]?.getD (zeros (cap a) (z a))) :=
    lookup_pt ht (Automatic.Poly.const i) (zeros_pt hc hz)
  cases op with
  | lit p => simp only [runStep,Lit]; fun_prop
  | add i j => simp only [runStep,Add]; fun_prop
  | sub i j => simp only [runStep,Sub]; fun_prop
  | mul i j => simp only [runStep,Mul]; fun_prop
  | divmod b i p => cases b <;> simp only [runStep,QuotRem,Bool.false_eq_true,Bool.true_eq,↓reduceIte] <;> fun_prop
  | cond i j a b => simp only [runStep,Cond]; fun_prop

lemma prog_pt {α : Type} [Coding α] (ops : List Step) {q : α → ℕ} {cap : α → List Bool} {z : α → ℕ}
    {table : α → Table} {st : α → BState}
    (hq : Poly q) (hc : Poly cap) (hz : Poly z) (ht : Poly table) (hs : Poly st) :
    Poly (fun a => runProg (q a) (cap a) (z a) ops (table a) (st a)) := by
  induction ops generalizing table st with
  | nil => exact Poly.pair ht hs
  | cons op ops ih =>
    let p := fun a => runStep op (q a) (cap a) (z a) (table a) (st a)
    have hp : Poly p := step_pt op hq hc hz ht hs
    apply ih (table := fun a => table a ++ [(p a).1]) (st := fun a => (p a).2)
    · exact Poly.comp Poly.list_append (Poly.pair ht (list_cons_comp (Poly.comp Poly.fst hp) (Automatic.Poly.const [])))
    · exact Poly.comp Poly.snd hp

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
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers SortToolbox SortToolbox.Engine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace SortToolbox
def outputs {α : Type} (idx : List ℕ) (table : List α) (dflt : α) : List α :=
  idx.map fun i => table[i]?.getD dflt
lemma labW_le_two_log2_q_add_two (D : FieldData) : D.labW ≤ 2 * Nat.log 2 D.q + 2 := by
  unfold FieldData.labW; rw [Nat.clog_le_iff_le_pow (by decide)]
  have hq : D.q < 2 ^ (Nat.log 2 D.q + 1) := Nat.lt_pow_succ_log_self (by decide) D.q
  exact le_of_lt (by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (Nat.log 2 D.q + 1) * 2 ^ (Nat.log 2 D.q + 1) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * Nat.log 2 D.q + 2) := by rw [← Nat.pow_add]; ring_nf)

def toInf {W : ℕ} (q : Qubits W) : ℕ → Bool := fun k => if hk : k < W then q ⟨k,hk⟩ else false

lemma inf_pad {m n : ℕ} (h : m ≤ n) (s : Qubits m) (j : ℕ) :
    toInf (padTo n s) j = toInf s j := by
  by_cases hj : j < m
  · simp [padTo, toInf, hj, lt_of_lt_of_le hj h]
  · by_cases hn : j < n <;> simp [padTo, toInf, hj, hn]
@[fun_prop] lemma indices_pt {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    (h : Poly l) : Poly (fun a => List.range (l a).length) := Poly.comp (f := fun xs : List β => List.range xs.length) Poly.list_indices h

lemma outputs_pt {α β : Type} [Coding α] [Coding β] [Inhabited β] (idx : List ℕ)
    {t : α → List β} {d : α → β} (ht : Poly t) (hd : Poly d) :
    Poly (fun x => outputs idx (t x) (d x)) := by
  unfold outputs
  exact Poly.list_map (lookup_pt (Poly.comp ht Poly.fst) Poly.snd (Poly.comp hd Poly.fst))
    (Automatic.Poly.const idx)

lemma flat_const {α β : Type} (a : List α) (b : List β) : (a.flatMap (fun _ => b)).length = a.length*b.length := by
  induction a with | nil => simp | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
end SortToolbox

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
end ZeroWordCircuit

namespace OfferBounds
lemma count_bounds (D : FieldData) (hd : 2<D.q) :
    0<rankCount D ∧ rankCount D≤D.q-2 ∧ D.q/2≤rankCount D := by
  have h0 : D.q-2≠0 := by omega
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1<2) (D.q-2)
  rw [pow_succ] at h2
  simp only [rankCount,rankBits,Nat.log2_eq_log_two]
  exact ⟨by positivity,h1,by omega⟩
end OfferBounds

namespace OfferOrbit
lemma delta_val {n : ℕ} [NeZero n] (a x : ZMod n) :
    (x.val+n-a.val)%n=(x-a).val := by
  have ha := ZMod.val_lt a
  rw [← ZMod.val_natCast]
  congr 1; rw [Nat.cast_sub (by omega : a.val≤x.val+n)]
  simp

lemma ext_modulus (D : FieldData) : D.q^2-1=(D.q-1)*(D.q+1) := by
  have h := D.one_lt_q
  zify [show 1≤D.q by omega, show 1≤D.q^2 by nlinarith]; ring

abbrev Fiber (D : FieldData) := ZMod (D.q+1)

def center (D : FieldData) (α : D.Lab) : Fiber D := ((α.val+(slot D α).toNat:ℕ):Fiber D)

lemma center_val (D : FieldData) (α : D.Lab) : (center D α).val=α.val+(slot D α).toNat := by
  have h := ZMod.val_lt α
  change α.val<D.q-1 at h
  have ht : α.val+(slot D α).toNat<D.q+1 := by cases slot D α <;> simp <;> omega
  simp only [center,ZMod.val_natCast,Nat.mod_eq_of_lt ht]
end OfferOrbit
namespace OfferUnrank
abbrev inverse := GL2QFT.Circuits.excOffer_unrank
end OfferUnrank

namespace ParityCircuit
def inputWord (l : List Bool) (off : ℕ) : Wires := (List.range l.length).map (off+·)
lemma four_le_labW (D : FieldData) (hq : 2 < D.q) : 4 ≤ D.labW := by
  by_contra h
  have hle : D.labW ≤ 3 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ 3 := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  nlinarith

lemma q_sq_le_two_pow_labW (D : FieldData) : D.q ^ 2 ≤ 2 ^ D.labW :=
  (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl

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

lemma input_fits (D : FieldData) (c : ℕ) : 4*D.labW+1 ≤ D.labW+suffixWidth D c := by
  have h := Nat.pow_le_pow_right (by omega : 0 < D.labW+2) (by omega : 2 ≤ c+2)
  unfold suffixWidth
  nlinarith [sq_nonneg (D.labW : ℤ)]

lemma low_word (D : FieldData) (hq : 2 < D.q) (c : ℕ) (γ : D.Lab) (μ : D.Irr) (j : Fin 3)
    (l : List Bool) (hw : l.length=D.labW) :
    bitsVal (extendQ (physical D c γ (.inl μ))) (inputWord l (j.val*D.labW)) = D.irrFields μ j := by
  have hf := input_fits D c
  have hfit := irrFields_lt D hq μ j
  apply bitsVal_eq_of_testBit
  · simpa [inputWord,hw] using hfit
  · intro k hk
    have hk' : k < D.labW := by simpa [inputWord,hw] using hk
    have hj : j.val<3 := j.isLt
    have hlow : j.val*D.labW+k < 3*D.labW := by
      have h := Nat.mul_le_mul_right D.labW (by omega : j.val+1≤3)
      rw [Nat.add_mul,Nat.one_mul] at h; omega
    have hsub : j.val*D.labW+k < suffixWidth D c := by omega
    have hidx : D.labW+(j.val*D.labW+k) < 4*D.labW := by omega
    have hwk : (inputWord l (j.val*D.labW))[k]=j.val*D.labW+k := by simp [inputWord]
    rw [hwk]
    simp only [extendQ,dif_pos hsub,physical,
      padTo,Fin.val_natAdd,dif_pos (by omega : D.labW+(j.val*D.labW+k) < 4*D.labW+1),gammaExtCode]
    change Fin.append _ _ (Fin.castAdd 1 (⟨_,hidx⟩ : Fin (4*D.labW))) = _
    rw [Fin.append_left]
    have hp : D.labW+(j.val*D.labW+k)=(j.val+1)*D.labW+k := by ring
    have hd : (D.labW+(j.val*D.labW+k))/D.labW=j.val+1 := by
      rw [hp,Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hk',zero_add]
    have hm : (D.labW+(j.val*D.labW+k))%D.labW=k := by
      rw [hp,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hk']
    simp only [FieldData.gammaIrrCode,packNat,hd,hm]
    fin_cases j <;> rfl
end ParityCircuit

namespace ShuffleFacts
lemma read_eq (s : ℕ → Bool) (l : List ℕ) : readBits s l=bitsVal s l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : s a <;> simp [readBits,bitsVal,h,ih]

lemma physical_word (D : FieldData) (hd : 2<D.q) (γ : D.Lab) (μ : D.Irr) (j : Fin 3) :
    word D (splitLanes D (physical D 0 γ (.inl μ))).1 j.val=D.irrFields μ j := by
  let l := List.replicate D.labW false
  have hw : l.length=D.labW := by simp [l]
  have he := ParityCircuit.low_word D hd 0 γ μ j l hw
  rw [word,read_eq,←he]
  simp only [ParityCircuit.inputWord,hw]
  apply bitsVal_congr
  intro y hy
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
  have hk' : k<D.labW := List.mem_range.mp hk
  have hj := j.isLt
  have H := lanes_fit D
  have hw' := Nat.mul_le_mul_right D.labW (show j.val+1≤3 by omega)
  rw [Nat.add_mul,Nat.one_mul] at hw'
  have hlow : j.val*D.labW+k<laneWidth D := by unfold laneWidth; omega
  have hfull : j.val*D.labW+k<suffixWidth D 0 := by omega
  simp [splitLanes,extendQ,hlow,hfull]
end ShuffleFacts

namespace FixingGateSynthesis.Num
@[fun_prop] theorem word_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩

@[fun_prop] theorem nat_asList_poly : Poly Nat.bits := ⟨PolyProgram.natAsList⟩
end FixingGateSynthesis.Num

namespace FixingGateSynthesis
def precisionScale (u : List Bool) : ℕ := Word.value (u.map (fun _ => false) ++ [true])
lemma scale_eq (u : List Bool) : precisionScale u = 2 ^ u.length := by
  have hz : Word.value (u.map (fun _ => false)) = 0 := Word.value_zero _ |>.2 (by simp)
  rw [precisionScale, Word.value_append, hz, List.length_map]
  simp [Word.value]
@[fun_prop] theorem scale_poly : Poly precisionScale := by
  unfold precisionScale
  apply Poly.comp Num.word_value_poly
  fun_prop
end FixingGateSynthesis
open FixingGateSynthesis

namespace CoinPrint
def rankRaw (q : ℕ) := precisionScale (q-2).bits.tail

lemma rankRaw_eq (D : FieldData) (hd : 2<D.q) : rankRaw D.q=rankCount D := by
  let m := D.q-2
  have hm : m≠0 := by dsimp [m]; omega
  have h0 := Nat.pow_log_le_self 2 hm
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1<2) m
  have hlen : m.bits.length=(Nat.log 2 m)+1 := by
    apply Nat.le_antisymm
    · exact SortToolbox.Fields.natBits_length_le_iff.mpr h1
    · by_contra hbad
      have he := SortToolbox.Fields.natBits_length_le_iff.mp (show m.bits.length≤Nat.log 2 m by omega)
      omega
  simp only [rankRaw,scale_eq,List.length_tail,rankCount,rankBits,Nat.log2_eq_log_two]
  change 2^(m.bits.length-1)=2^Nat.log 2 m
  rw [hlen]; simp

@[fun_prop] lemma rankRaw_poly : Poly rankRaw := by unfold rankRaw; fun_prop
end CoinPrint
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
namespace SortToolbox.Linear

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    act A (ψ + φ) = act A ψ + act A φ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_smul]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ x ∈ s, f x) = ∑ x ∈ s, act A (f x) := by
  induction s using Finset.cons_induction with
  | empty => apply WithLp.ofLp_injective; simp [act]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, act U (ket (cin x)) = ket (cout (f x))) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]; simp [embedVec, ket_apply, eq_comm]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_; split_ifs
            · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ x : X, ψ x * (if cout (f x) = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)
end SortToolbox.Linear
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers SortToolbox SortToolbox.Engine
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace ShuffleKernel

inductive Op
  | fixed (s : Step)
  | rankMod (i : ℕ)
deriving Inhabited

def lower (L : ℕ) : Op → Step
  | .fixed s => s
  | .rankMod i => .divmod false i (.num L)

lemma prog_poly {α : Type} [Coding α] (ops : List Op) {q L z : α → ℕ} {cap : α → List Bool}
    {t : α → Table} {st : α → BState} (hq : Poly q) (hL : Poly L) (hc : Poly cap) (hz : Poly z)
    (ht : Poly t) (hs : Poly st) :
    Poly (fun a => runProg (q a) (cap a) (z a) (ops.map (lower (L a))) (t a) (st a)) := by
  induction ops generalizing t st with
  | nil => simpa only [List.map_nil,runProg] using Poly.pair ht hs
  | cons op ops ih =>
    let p := fun a => runStep (lower (L a) op) (q a) (cap a) (z a) (t a) (st a)
    have hp : Poly p := by
      cases op with
      | fixed s => exact step_pt s hq hc hz ht hs
      | rankMod i =>
        have hw := lookup_pt ht (Automatic.Poly.const i) (zeros_pt hc hz)
        unfold p; simp only [lower,runStep,Parameter.val,QuotRem,Bool.false_eq_true,if_false]
        fun_prop
    simp only [List.map_cons,runProg]
    apply ih
    · have hh : Poly (fun a => [((p a).1)]) := by fun_prop
      exact list_append_comp ht hh
    · exact Poly.comp (f := @Prod.snd Wires BState) Poly.snd hp

lemma grow {w u v a b : ℕ} (hw : 0<w) (hu : 0<u) (hv : 0<v)
    (ha : a<2^(u*w)) (hb : b<2^(v*w)) :
    a+b<2^((u+v)*w) ∧ a*b<2^((u+v)*w) := by
  rw [Nat.add_mul,pow_add]
  have h1 : 2≤2^(u*w) := Nat.one_lt_two_pow (Nat.mul_ne_zero hu.ne' hw.ne')
  have h2 : 2≤2^(v*w) := Nat.one_lt_two_pow (Nat.mul_ne_zero hv.ne' hw.ne')
  have hh : 2^(u*w)+2^(v*w)≤2^(u*w)*2^(v*w) := by
    nlinarith [Nat.mul_sub_left_distrib (2^(u*w)-1) (2^(v*w)) 1,
      Nat.sub_add_cancel (by omega : 1≤2^(u*w)),Nat.sub_add_cancel (by omega : 1≤2^(v*w))]
  exact ⟨by omega,Nat.mul_lt_mul_of_lt_of_lt ha hb⟩

lemma inc {w u v a : ℕ} (ha : a<2^(u*w)) (hu : u≤v) : a<2^(v*w) :=
  ha.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w hu))

lemma step_continue {ops : List Step} {q L : ℕ} {v u : List ℕ} {op : Step} {idx : List ℕ}
    {res : List ℕ} (h : v++[valStep op q L v]=u) (next : outputs idx (valProg q L ops u) 0=res) :
    outputs idx (valProg q L (op::ops) v) 0=res := by rw [valProg,h]; exact next

end ShuffleKernel
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open SortToolbox SortToolbox.Engine
namespace ShuffleKernel

def forwardOps (b : Bool) : List Op :=
  [.fixed (.lit (.num 0)),
   .fixed (.lit (.num 1)),
   .fixed (.lit (.num 2)),
   .fixed (.lit (.num 3)),
   .fixed (.lit (.num 4)),
   .fixed (.lit .split),
   .fixed (.lit .norm),
   .fixed (.lit .order),
   .fixed (.lit (.num b.toNat)),
   .fixed (.mul 9 12),
   .fixed (.add 0 13),
   .fixed (.divmod true 14 (.num 2)),
   .fixed (.divmod false 15 .split),
   .fixed (.add 16 16),
   .fixed (.cond 17 9 4 5),
   .fixed (.add 16 18),
   .fixed (.cond 4 1 4 5),
   .fixed (.cond 1 4 4 20),
   .fixed (.cond 5 1 4 5),
   .fixed (.cond 1 5 4 22),
   .fixed (.cond 6 1 4 5),
   .fixed (.cond 1 6 4 24),
   .fixed (.cond 8 1 4 5),
   .fixed (.cond 1 8 4 26),
   .fixed (.divmod false 17 .split),
   .fixed (.cond 0 28 4 5),
   .fixed (.cond 28 0 4 29),
   .fixed (.cond 12 18 4 5),
   .fixed (.cond 18 12 4 31),
   .fixed (.cond 4 3 4 5),
   .fixed (.cond 3 4 4 33),
   .fixed (.cond 4 30 32 4),
   .fixed (.cond 4 35 34 4),
   .rankMod 2,
   .fixed (.add 37 5),
   .fixed (.divmod true 9 (.num 2)),
   .fixed (.add 16 39),
   .fixed (.divmod false 40 .split),
   .fixed (.add 41 41),
   .fixed (.divmod false 42 .split),
   .fixed (.cond 0 43 4 5),
   .fixed (.cond 43 0 4 44),
   .fixed (.cond 16 41 4 5),
   .fixed (.cond 41 16 4 46),
   .fixed (.cond 4 47 4 45),
   .fixed (.add 16 38),
   .fixed (.divmod false 49 .split),
   .fixed (.add 16 9),
   .fixed (.sub 51 38),
   .fixed (.divmod false 52 .split),
   .fixed (.cond 50 53 50 53),
   .fixed (.cond 50 53 53 50),
   .fixed (.add 19 38),
   .fixed (.divmod false 56 .norm),
   .fixed (.add 19 10),
   .fixed (.sub 58 38),
   .fixed (.divmod false 59 .norm),
   .fixed (.cond 57 60 57 60),
   .fixed (.cond 57 60 60 57),
   .fixed (.cond 54 55 5 4),
   .fixed (.add 54 55),
   .fixed (.divmod false 64 .split),
   .fixed (.cond 0 65 4 5),
   .fixed (.cond 65 0 4 66),
   .fixed (.add 54 9),
   .fixed (.sub 68 16),
   .fixed (.divmod false 69 .split),
   .fixed (.add 16 9),
   .fixed (.sub 71 54),
   .fixed (.divmod false 72 .split),
   .fixed (.cond 70 73 70 73),
   .fixed (.sub 74 5),
   .rankMod 75,
   .fixed (.cond 37 76 4 5),
   .fixed (.cond 76 37 4 77),
   .fixed (.cond 4 63 67 4),
   .fixed (.cond 4 79 78 4),
   .fixed (.mul 9 61),
   .fixed (.add 0 81),
   .fixed (.divmod false 82 .norm),
   .fixed (.cond 4 83 5 4),
   .fixed (.mul 11 82),
   .fixed (.divmod false 85 .squareMinusOne),
   .fixed (.cond 86 82 4 5),
   .fixed (.divmod false 82 .split),
   .fixed (.cond 0 88 4 5),
   .fixed (.cond 88 0 4 89),
   .fixed (.divmod true 82 .split),
   .fixed (.add 91 10),
   .fixed (.sub 92 19),
   .fixed (.divmod false 93 .norm),
   .fixed (.add 19 10),
   .fixed (.sub 95 91),
   .fixed (.divmod false 96 .norm),
   .fixed (.cond 94 97 94 97),
   .fixed (.sub 98 5),
   .rankMod 99,
   .fixed (.cond 37 100 4 5),
   .fixed (.cond 100 37 4 101),
   .fixed (.cond 4 84 87 4),
   .fixed (.cond 4 90 102 4),
   .fixed (.cond 4 103 104 4),
   .fixed (.cond 4 25 80 105),
   .fixed (.cond 4 27 48 106),
   .fixed (.cond 4 23 5 107),
   .fixed (.cond 4 21 5 108),
   .fixed (.cond 4 36 109 4),
   .fixed (.cond 4 25 6 7),
   .fixed (.cond 4 27 5 111),
   .fixed (.cond 4 23 5 112),
   .fixed (.cond 4 21 4 113),
   .fixed (.cond 4 25 54 82),
   .fixed (.cond 4 27 41 115),
   .fixed (.cond 4 23 16 116),
   .fixed (.cond 4 21 16 117),
   .fixed (.cond 4 25 55 4),
   .fixed (.cond 4 27 4 119),
   .fixed (.cond 4 23 4 120),
   .fixed (.cond 4 21 4 121),
   .fixed (.cond 4 110 114 4),
   .fixed (.cond 4 110 118 4),
   .fixed (.cond 4 110 122 4)]

def forwardOutputs : List ℕ := [123, 124, 125, 110]

def forwardNat (b : Bool) (q L gamma typeTag param coinBit : ℕ) : List ℕ :=
  let zero := 0
  let one := 1
  let two := 2
  let three := 3
  let four := 4
  let m := q-1
  let n := q+1
  let qWord := q
  let carryBit := b.toNat
  let rootShift := m*carryBit
  let rootFull := gamma+rootShift
  let rootHalf := rootFull/2
  let root := rootHalf%(q-1)
  let twiceRoot := root+root
  let carryVal := if twiceRoot < m then zero else one
  let center := root+carryVal
  let isDetDown := if zero< typeTag then zero else one
  let isDet := if typeTag< zero then zero else isDetDown
  let isOwnDown := if one< typeTag then zero else one
  let isOwn := if typeTag< one then zero else isOwnDown
  let isPSDown := if two< typeTag then zero else one
  let isPS := if typeTag< two then zero else isPSDown
  let isOtherDown := if four< typeTag then zero else one
  let isOther := if typeTag< four then zero else isOtherDown
  let gcheck := twiceRoot%(q-1)
  let rootOKDown := if gamma< gcheck then zero else one
  let rootOK := if gcheck< gamma then zero else rootOKDown
  let carryOKDown := if carryBit< carryVal then zero else one
  let carryOK := if carryVal< carryBit then zero else carryOKDown
  let coinOKDown := if zero< coinBit then zero else one
  let coinOK := if coinBit< zero then zero else coinOKDown
  let rootActive := if zero< rootOK then carryOK else zero
  let sourceOK := if zero< rootActive then coinOK else zero
  let j := param%L
  let d := j+one
  let halfM := m/2
  let stLift := root+halfM
  let stRoot := stLift%(q-1)
  let stTwo := stRoot+stRoot
  let stG := stTwo%(q-1)
  let stOKGDown := if gamma< stG then zero else one
  let stOKG := if stG< gamma then zero else stOKGDown
  let stSameDown := if root< stRoot then zero else one
  let stSame := if stRoot< root then zero else stSameDown
  let stOK := if zero< stSame then zero else stOKG
  let pPosLift := root+d
  let pPos := pPosLift%(q-1)
  let pNegShift := root+m
  let pNegMinus := pNegShift-d
  let pNeg := pNegMinus%(q-1)
  let pLow := if pPos< pNeg then pPos else pNeg
  let pHigh := if pPos< pNeg then pNeg else pPos
  let cPosLift := center+d
  let cPos := cPosLift%(q+1)
  let cNegShift := center+n
  let cNegMinus := cNegShift-d
  let cNeg := cNegMinus%(q+1)
  let cLow := if cPos< cNeg then cPos else cNeg
  let cHigh := if cPos< cNeg then cNeg else cPos
  let pDistinct := if pLow< pHigh then one else zero
  let pSum := pLow+pHigh
  let pG := pSum%(q-1)
  let pGoodGDown := if gamma< pG then zero else one
  let pGoodG := if pG< gamma then zero else pGoodGDown
  let pInverseShift := pLow+m
  let pInverseMinus := pInverseShift-root
  let pInversePlus := pInverseMinus%(q-1)
  let pInverseRevShift := root+m
  let pInverseRevMinus := pInverseRevShift-pLow
  let pInverseRev := pInverseRevMinus%(q-1)
  let pInverseMin := if pInversePlus< pInverseRev then pInversePlus else pInverseRev
  let pInverseLess := pInverseMin-one
  let pInverse := pInverseLess%L
  let pGoodJDown := if j< pInverse then zero else one
  let pGoodJ := if pInverse< j then zero else pGoodJDown
  let pGood1 := if zero< pDistinct then pGoodG else zero
  let pOK := if zero< pGood1 then pGoodJ else zero
  let cScaled := m*cLow
  let cLabel := gamma+cScaled
  let cModN := cLabel%(q+1)
  let cRegular := if zero< cModN then one else zero
  let cFrobRaw := qWord*cLabel
  let cFrob := cFrobRaw%(q*q-1)
  let cCanon := if cFrob< cLabel then zero else one
  let cG := cLabel%(q-1)
  let cGoodGDown := if gamma< cG then zero else one
  let cGoodG := if cG< gamma then zero else cGoodGDown
  let cT := cLabel/(q-1)
  let cInverseShift := cT+n
  let cInverseMinus := cInverseShift-center
  let cInversePlus := cInverseMinus%(q+1)
  let cInverseRevShift := center+n
  let cInverseRevMinus := cInverseRevShift-cT
  let cInverseRev := cInverseRevMinus%(q+1)
  let cInverseMin := if cInversePlus< cInverseRev then cInversePlus else cInverseRev
  let cInverseLess := cInverseMin-one
  let cInverse := cInverseLess%L
  let cGoodJDown := if j< cInverse then zero else one
  let cGoodJ := if cInverse< j then zero else cGoodJDown
  let cGood1 := if zero< cRegular then cCanon else zero
  let cGood2 := if zero< cGoodG then cGoodJ else zero
  let cOK := if zero< cGood1 then cGood2 else zero
  let rowOKPC := if zero< isPS then pOK else cOK
  let rowOKOther := if zero< isOther then stOK else rowOKPC
  let rowOKSt := if zero< isOwn then one else rowOKOther
  let rowOK := if zero< isDet then one else rowOKSt
  let valid := if zero< sourceOK then rowOK else zero
  let repTagPC := if zero< isPS then two else three
  let repTagOther := if zero< isOther then one else repTagPC
  let repTagSt := if zero< isOwn then one else repTagOther
  let repTag := if zero< isDet then zero else repTagSt
  let repXPC := if zero< isPS then pLow else cLabel
  let repXOther := if zero< isOther then stRoot else repXPC
  let repXSt := if zero< isOwn then root else repXOther
  let repX := if zero< isDet then root else repXSt
  let repYPC := if zero< isPS then pHigh else zero
  let repYOther := if zero< isOther then zero else repYPC
  let repYSt := if zero< isOwn then zero else repYOther
  let repY := if zero< isDet then zero else repYSt
  let tagOut := if zero< valid then repTag else zero
  let xOut := if zero< valid then repX else zero
  let yOut := if zero< valid then repY else zero
  [tagOut, xOut, yOut, valid]

lemma forward_eval (b : Bool) (q L w gamma typeTag param coinBit : ℕ) (hq : 2< q) (hR : q*q≤2^w)
    (hL : 0< L) (hLu : L≤ q-2) (hg : gamma<2^w) (ht : typeTag<2^w) (hx : param<2^w) (hc : coinBit<2^w) :
    outputs forwardOutputs (valProg q (10*w) ((forwardOps b).map (lower L)) [gamma,typeTag,param,coinBit]) 0=
      forwardNat b q L gamma typeTag param coinBit := by
  have hh : 4<2^w := by nlinarith
  have hw : 0< w := by by_contra hu; rw [show w=0 by omega] at hh; omega
  let zero := 0
  let one := 1
  let two := 2
  let three := 3
  let four := 4
  let m := q-1
  let n := q+1
  let qWord := q
  let carryBit := b.toNat
  let rootShift := m*carryBit
  let rootFull := gamma+rootShift
  let rootHalf := rootFull/2
  let root := rootHalf%(q-1)
  let twiceRoot := root+root
  let carryVal := if twiceRoot < m then zero else one
  let center := root+carryVal
  let isDetDown := if zero< typeTag then zero else one
  let isDet := if typeTag< zero then zero else isDetDown
  let isOwnDown := if one< typeTag then zero else one
  let isOwn := if typeTag< one then zero else isOwnDown
  let isPSDown := if two< typeTag then zero else one
  let isPS := if typeTag< two then zero else isPSDown
  let isOtherDown := if four< typeTag then zero else one
  let isOther := if typeTag< four then zero else isOtherDown
  let gcheck := twiceRoot%(q-1)
  let rootOKDown := if gamma< gcheck then zero else one
  let rootOK := if gcheck< gamma then zero else rootOKDown
  let carryOKDown := if carryBit< carryVal then zero else one
  let carryOK := if carryVal< carryBit then zero else carryOKDown
  let coinOKDown := if zero< coinBit then zero else one
  let coinOK := if coinBit< zero then zero else coinOKDown
  let rootActive := if zero< rootOK then carryOK else zero
  let sourceOK := if zero< rootActive then coinOK else zero
  let j := param%L
  let d := j+one
  let halfM := m/2
  let stLift := root+halfM
  let stRoot := stLift%(q-1)
  let stTwo := stRoot+stRoot
  let stG := stTwo%(q-1)
  let stOKGDown := if gamma< stG then zero else one
  let stOKG := if stG< gamma then zero else stOKGDown
  let stSameDown := if root< stRoot then zero else one
  let stSame := if stRoot< root then zero else stSameDown
  let stOK := if zero< stSame then zero else stOKG
  let pPosLift := root+d
  let pPos := pPosLift%(q-1)
  let pNegShift := root+m
  let pNegMinus := pNegShift-d
  let pNeg := pNegMinus%(q-1)
  let pLow := if pPos< pNeg then pPos else pNeg
  let pHigh := if pPos< pNeg then pNeg else pPos
  let cPosLift := center+d
  let cPos := cPosLift%(q+1)
  let cNegShift := center+n
  let cNegMinus := cNegShift-d
  let cNeg := cNegMinus%(q+1)
  let cLow := if cPos< cNeg then cPos else cNeg
  let cHigh := if cPos< cNeg then cNeg else cPos
  let pDistinct := if pLow< pHigh then one else zero
  let pSum := pLow+pHigh
  let pG := pSum%(q-1)
  let pGoodGDown := if gamma< pG then zero else one
  let pGoodG := if pG< gamma then zero else pGoodGDown
  let pInverseShift := pLow+m
  let pInverseMinus := pInverseShift-root
  let pInversePlus := pInverseMinus%(q-1)
  let pInverseRevShift := root+m
  let pInverseRevMinus := pInverseRevShift-pLow
  let pInverseRev := pInverseRevMinus%(q-1)
  let pInverseMin := if pInversePlus< pInverseRev then pInversePlus else pInverseRev
  let pInverseLess := pInverseMin-one
  let pInverse := pInverseLess%L
  let pGoodJDown := if j< pInverse then zero else one
  let pGoodJ := if pInverse< j then zero else pGoodJDown
  let pGood1 := if zero< pDistinct then pGoodG else zero
  let pOK := if zero< pGood1 then pGoodJ else zero
  let cScaled := m*cLow
  let cLabel := gamma+cScaled
  let cModN := cLabel%(q+1)
  let cRegular := if zero< cModN then one else zero
  let cFrobRaw := qWord*cLabel
  let cFrob := cFrobRaw%(q*q-1)
  let cCanon := if cFrob< cLabel then zero else one
  let cG := cLabel%(q-1)
  let cGoodGDown := if gamma< cG then zero else one
  let cGoodG := if cG< gamma then zero else cGoodGDown
  let cT := cLabel/(q-1)
  let cInverseShift := cT+n
  let cInverseMinus := cInverseShift-center
  let cInversePlus := cInverseMinus%(q+1)
  let cInverseRevShift := center+n
  let cInverseRevMinus := cInverseRevShift-cT
  let cInverseRev := cInverseRevMinus%(q+1)
  let cInverseMin := if cInversePlus< cInverseRev then cInversePlus else cInverseRev
  let cInverseLess := cInverseMin-one
  let cInverse := cInverseLess%L
  let cGoodJDown := if j< cInverse then zero else one
  let cGoodJ := if cInverse< j then zero else cGoodJDown
  let cGood1 := if zero< cRegular then cCanon else zero
  let cGood2 := if zero< cGoodG then cGoodJ else zero
  let cOK := if zero< cGood1 then cGood2 else zero
  let rowOKPC := if zero< isPS then pOK else cOK
  let rowOKOther := if zero< isOther then stOK else rowOKPC
  let rowOKSt := if zero< isOwn then one else rowOKOther
  let rowOK := if zero< isDet then one else rowOKSt
  let valid := if zero< sourceOK then rowOK else zero
  let repTagPC := if zero< isPS then two else three
  let repTagOther := if zero< isOther then one else repTagPC
  let repTagSt := if zero< isOwn then one else repTagOther
  let repTag := if zero< isDet then zero else repTagSt
  let repXPC := if zero< isPS then pLow else cLabel
  let repXOther := if zero< isOther then stRoot else repXPC
  let repXSt := if zero< isOwn then root else repXOther
  let repX := if zero< isDet then root else repXSt
  let repYPC := if zero< isPS then pHigh else zero
  let repYOther := if zero< isOther then zero else repYPC
  let repYSt := if zero< isOwn then zero else repYOther
  let repY := if zero< isDet then zero else repYSt
  let tagOut := if zero< valid then repTag else zero
  let xOut := if zero< valid then repX else zero
  let yOut := if zero< valid then repY else zero
  have B_gamma : gamma<2^(1*w) := by simpa using hg
  have B_typeTag : typeTag<2^(1*w) := by simpa using ht
  have B_param : param<2^(1*w) := by simpa using hx
  have B_coinBit : coinBit<2^(1*w) := by simpa using hc
  let V0 : List ℕ := [gamma,typeTag,param,coinBit]
  have B_zero : zero<2^(1*w) := by rw [Nat.one_mul]; change (0) < 2^w; omega
  let V1 : List ℕ := [gamma, typeTag, param, coinBit, zero]
  have E0 : V0++[valStep (lower L (.fixed (.lit (.num 0)))) q (10*w) V0]=V1 := by
    change V0++[zero%2^(10*w)]=V0++[zero]
    rw [Nat.mod_eq_of_lt (inc B_zero (by decide : 1≤10))]
  have B_one : one<2^(1*w) := by rw [Nat.one_mul]; change (1) < 2^w; omega
  let V2 : List ℕ := [gamma, typeTag, param, coinBit, zero, one]
  have E1 : V1++[valStep (lower L (.fixed (.lit (.num 1)))) q (10*w) V1]=V2 := by
    change V1++[one%2^(10*w)]=V1++[one]
    rw [Nat.mod_eq_of_lt (inc B_one (by decide : 1≤10))]
  have B_two : two<2^(1*w) := by rw [Nat.one_mul]; change (2) < 2^w; omega
  let V3 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two]
  have E2 : V2++[valStep (lower L (.fixed (.lit (.num 2)))) q (10*w) V2]=V3 := by
    change V2++[two%2^(10*w)]=V2++[two]
    rw [Nat.mod_eq_of_lt (inc B_two (by decide : 1≤10))]
  have B_three : three<2^(1*w) := by rw [Nat.one_mul]; change (3) < 2^w; omega
  let V4 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three]
  have E3 : V3++[valStep (lower L (.fixed (.lit (.num 3)))) q (10*w) V3]=V4 := by
    change V3++[three%2^(10*w)]=V3++[three]
    rw [Nat.mod_eq_of_lt (inc B_three (by decide : 1≤10))]
  have B_four : four<2^(1*w) := by rw [Nat.one_mul]; change (4) < 2^w; omega
  let V5 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four]
  have E4 : V4++[valStep (lower L (.fixed (.lit (.num 4)))) q (10*w) V4]=V5 := by
    change V4++[four%2^(10*w)]=V4++[four]
    rw [Nat.mod_eq_of_lt (inc B_four (by decide : 1≤10))]
  have B_m : m<2^(1*w) := by rw [Nat.one_mul]; change (q-1) < 2^w; exact (Nat.sub_le q 1).trans_lt (by nlinarith only [hq,hR])
  let V6 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m]
  have E5 : V5++[valStep (lower L (.fixed (.lit .split))) q (10*w) V5]=V6 := by
    change V5++[m%2^(10*w)]=V5++[m]
    rw [Nat.mod_eq_of_lt (inc B_m (by decide : 1≤10))]
  have B_n : n<2^(1*w) := by rw [Nat.one_mul]; change (q+1) < 2^w; nlinarith only [hR,hq]
  let V7 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n]
  have E6 : V6++[valStep (lower L (.fixed (.lit .norm))) q (10*w) V6]=V7 := by
    change V6++[n%2^(10*w)]=V6++[n]
    rw [Nat.mod_eq_of_lt (inc B_n (by decide : 1≤10))]
  have B_qWord : qWord<2^(1*w) := by rw [Nat.one_mul]; change (q) < 2^w; nlinarith only [hR,hq]
  let V8 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord]
  have E7 : V7++[valStep (lower L (.fixed (.lit .order))) q (10*w) V7]=V8 := by
    change V7++[qWord%2^(10*w)]=V7++[qWord]
    rw [Nat.mod_eq_of_lt (inc B_qWord (by decide : 1≤10))]
  have B_carryBit : carryBit<2^(1*w) := by rw [Nat.one_mul]; change (b.toNat) < 2^w; cases b <;> simp <;> omega
  let V9 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit]
  have E8 : V8++[valStep (lower L (.fixed (.lit (.num b.toNat)))) q (10*w) V8]=V9 := by
    change V8++[carryBit%2^(10*w)]=V8++[carryBit]
    rw [Nat.mod_eq_of_lt (inc B_carryBit (by decide : 1≤10))]
  have B_rootShift : rootShift<2^(2*w) := by exact (grow hw (by decide) (by decide) B_m B_carryBit).2
  let V10 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift]
  have E9 : V9++[valStep (lower L (.fixed (.mul 9 12))) q (10*w) V9]=V10 := by
    change V9++[rootShift%2^(10*w)]=V9++[rootShift]
    rw [Nat.mod_eq_of_lt (inc B_rootShift (by decide : 2≤10))]
  have B_rootFull : rootFull<2^(3*w) := by exact (grow hw (by decide) (by decide) B_gamma B_rootShift).1
  let V11 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull]
  have E10 : V10++[valStep (lower L (.fixed (.add 0 13))) q (10*w) V10]=V11 := by
    change V10++[rootFull%2^(10*w)]=V10++[rootFull]
    rw [Nat.mod_eq_of_lt (inc B_rootFull (by decide : 3≤10))]
  have B_rootHalf : rootHalf<2^(3*w) := by exact lt_of_le_of_lt (Nat.div_le_self _ _) B_rootFull
  let V12 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf]
  have E11 : V11++[valStep (lower L (.fixed (.divmod true 14 (.num 2)))) q (10*w) V11]=V12 := by
    rfl
  have B_root : root<2^(3*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_rootHalf
  let V13 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root]
  have E12 : V12++[valStep (lower L (.fixed (.divmod false 15 .split))) q (10*w) V12]=V13 := by
    rfl
  have B_twiceRoot : twiceRoot<2^(6*w) := by exact (grow hw (by decide) (by decide) B_root B_root).1
  let V14 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot]
  have E13 : V13++[valStep (lower L (.fixed (.add 16 16))) q (10*w) V13]=V14 := by
    change V13++[twiceRoot%2^(10*w)]=V13++[twiceRoot]
    rw [Nat.mod_eq_of_lt (inc B_twiceRoot (by decide : 6≤10))]
  have B_carryVal : carryVal<2^(1*w) := by change (if twiceRoot < m then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V15 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal]
  have E14 : V14++[valStep (lower L (.fixed (.cond 17 9 4 5))) q (10*w) V14]=V15 := by
    rfl
  have B_center : center<2^(4*w) := by exact (grow hw (by decide) (by decide) B_root B_carryVal).1
  let V16 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center]
  have E15 : V15++[valStep (lower L (.fixed (.add 16 18))) q (10*w) V15]=V16 := by
    change V15++[center%2^(10*w)]=V15++[center]
    rw [Nat.mod_eq_of_lt (inc B_center (by decide : 4≤10))]
  have B_isDetDown : isDetDown<2^(1*w) := by change (if zero < typeTag then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V17 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown]
  have E16 : V16++[valStep (lower L (.fixed (.cond 4 1 4 5))) q (10*w) V16]=V17 := by
    rfl
  have B_isDet : isDet<2^(1*w) := by change (if typeTag < zero then zero else isDetDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_isDetDown (by decide)
  let V18 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet]
  have E17 : V17++[valStep (lower L (.fixed (.cond 1 4 4 20))) q (10*w) V17]=V18 := by
    rfl
  have B_isOwnDown : isOwnDown<2^(1*w) := by change (if one < typeTag then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V19 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown]
  have E18 : V18++[valStep (lower L (.fixed (.cond 5 1 4 5))) q (10*w) V18]=V19 := by
    rfl
  have B_isOwn : isOwn<2^(1*w) := by change (if typeTag < one then zero else isOwnDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_isOwnDown (by decide)
  let V20 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn]
  have E19 : V19++[valStep (lower L (.fixed (.cond 1 5 4 22))) q (10*w) V19]=V20 := by
    rfl
  have B_isPSDown : isPSDown<2^(1*w) := by change (if two < typeTag then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V21 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown]
  have E20 : V20++[valStep (lower L (.fixed (.cond 6 1 4 5))) q (10*w) V20]=V21 := by
    rfl
  have B_isPS : isPS<2^(1*w) := by change (if typeTag < two then zero else isPSDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_isPSDown (by decide)
  let V22 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS]
  have E21 : V21++[valStep (lower L (.fixed (.cond 1 6 4 24))) q (10*w) V21]=V22 := by
    rfl
  have B_isOtherDown : isOtherDown<2^(1*w) := by change (if four < typeTag then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V23 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown]
  have E22 : V22++[valStep (lower L (.fixed (.cond 8 1 4 5))) q (10*w) V22]=V23 := by
    rfl
  have B_isOther : isOther<2^(1*w) := by change (if typeTag < four then zero else isOtherDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_isOtherDown (by decide)
  let V24 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther]
  have E23 : V23++[valStep (lower L (.fixed (.cond 1 8 4 26))) q (10*w) V23]=V24 := by
    rfl
  have B_gcheck : gcheck<2^(6*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_twiceRoot
  let V25 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck]
  have E24 : V24++[valStep (lower L (.fixed (.divmod false 17 .split))) q (10*w) V24]=V25 := by
    rfl
  have B_rootOKDown : rootOKDown<2^(1*w) := by change (if gamma < gcheck then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V26 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown]
  have E25 : V25++[valStep (lower L (.fixed (.cond 0 28 4 5))) q (10*w) V25]=V26 := by
    rfl
  have B_rootOK : rootOK<2^(1*w) := by change (if gcheck < gamma then zero else rootOKDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_rootOKDown (by decide)
  let V27 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK]
  have E26 : V26++[valStep (lower L (.fixed (.cond 28 0 4 29))) q (10*w) V26]=V27 := by
    rfl
  have B_carryOKDown : carryOKDown<2^(1*w) := by change (if carryBit < carryVal then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V28 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown]
  have E27 : V27++[valStep (lower L (.fixed (.cond 12 18 4 5))) q (10*w) V27]=V28 := by
    rfl
  have B_carryOK : carryOK<2^(1*w) := by change (if carryVal < carryBit then zero else carryOKDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_carryOKDown (by decide)
  let V29 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK]
  have E28 : V28++[valStep (lower L (.fixed (.cond 18 12 4 31))) q (10*w) V28]=V29 := by
    rfl
  have B_coinOKDown : coinOKDown<2^(1*w) := by change (if zero < coinBit then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V30 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown]
  have E29 : V29++[valStep (lower L (.fixed (.cond 4 3 4 5))) q (10*w) V29]=V30 := by
    rfl
  have B_coinOK : coinOK<2^(1*w) := by change (if coinBit < zero then zero else coinOKDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_coinOKDown (by decide)
  let V31 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK]
  have E30 : V30++[valStep (lower L (.fixed (.cond 3 4 4 33))) q (10*w) V30]=V31 := by
    rfl
  have B_rootActive : rootActive<2^(1*w) := by change (if zero < rootOK then carryOK else zero)<_; split <;> first | exact inc B_carryOK (by decide) | exact inc B_zero (by decide)
  let V32 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive]
  have E31 : V31++[valStep (lower L (.fixed (.cond 4 30 32 4))) q (10*w) V31]=V32 := by
    rfl
  have B_sourceOK : sourceOK<2^(1*w) := by change (if zero < rootActive then coinOK else zero)<_; split <;> first | exact inc B_coinOK (by decide) | exact inc B_zero (by decide)
  let V33 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK]
  have E32 : V32++[valStep (lower L (.fixed (.cond 4 35 34 4))) q (10*w) V32]=V33 := by
    rfl
  have B_j : j<2^(1*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_param
  let V34 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j]
  have E33 : V33++[valStep (lower L (.rankMod 2)) q (10*w) V33]=V34 := by
    rfl
  have B_d : d<2^(2*w) := by exact (grow hw (by decide) (by decide) B_j B_one).1
  let V35 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d]
  have E34 : V34++[valStep (lower L (.fixed (.add 37 5))) q (10*w) V34]=V35 := by
    change V34++[d%2^(10*w)]=V34++[d]
    rw [Nat.mod_eq_of_lt (inc B_d (by decide : 2≤10))]
  have B_halfM : halfM<2^(1*w) := by exact lt_of_le_of_lt (Nat.div_le_self _ _) B_m
  let V36 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM]
  have E35 : V35++[valStep (lower L (.fixed (.divmod true 9 (.num 2)))) q (10*w) V35]=V36 := by
    rfl
  have B_stLift : stLift<2^(4*w) := by exact (grow hw (by decide) (by decide) B_root B_halfM).1
  let V37 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift]
  have E36 : V36++[valStep (lower L (.fixed (.add 16 39))) q (10*w) V36]=V37 := by
    change V36++[stLift%2^(10*w)]=V36++[stLift]
    rw [Nat.mod_eq_of_lt (inc B_stLift (by decide : 4≤10))]
  have B_stRoot : stRoot<2^(4*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_stLift
  let V38 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot]
  have E37 : V37++[valStep (lower L (.fixed (.divmod false 40 .split))) q (10*w) V37]=V38 := by
    rfl
  have B_stTwo : stTwo<2^(8*w) := by exact (grow hw (by decide) (by decide) B_stRoot B_stRoot).1
  let V39 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo]
  have E38 : V38++[valStep (lower L (.fixed (.add 41 41))) q (10*w) V38]=V39 := by
    change V38++[stTwo%2^(10*w)]=V38++[stTwo]
    rw [Nat.mod_eq_of_lt (inc B_stTwo (by decide : 8≤10))]
  have B_stG : stG<2^(8*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_stTwo
  let V40 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG]
  have E39 : V39++[valStep (lower L (.fixed (.divmod false 42 .split))) q (10*w) V39]=V40 := by
    rfl
  have B_stOKGDown : stOKGDown<2^(1*w) := by change (if gamma < stG then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V41 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown]
  have E40 : V40++[valStep (lower L (.fixed (.cond 0 43 4 5))) q (10*w) V40]=V41 := by
    rfl
  have B_stOKG : stOKG<2^(1*w) := by change (if stG < gamma then zero else stOKGDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_stOKGDown (by decide)
  let V42 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG]
  have E41 : V41++[valStep (lower L (.fixed (.cond 43 0 4 44))) q (10*w) V41]=V42 := by
    rfl
  have B_stSameDown : stSameDown<2^(1*w) := by change (if root < stRoot then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V43 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown]
  have E42 : V42++[valStep (lower L (.fixed (.cond 16 41 4 5))) q (10*w) V42]=V43 := by
    rfl
  have B_stSame : stSame<2^(1*w) := by change (if stRoot < root then zero else stSameDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_stSameDown (by decide)
  let V44 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame]
  have E43 : V43++[valStep (lower L (.fixed (.cond 41 16 4 46))) q (10*w) V43]=V44 := by
    rfl
  have B_stOK : stOK<2^(1*w) := by change (if zero < stSame then zero else stOKG)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_stOKG (by decide)
  let V45 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK]
  have E44 : V44++[valStep (lower L (.fixed (.cond 4 47 4 45))) q (10*w) V44]=V45 := by
    rfl
  have B_pPosLift : pPosLift<2^(5*w) := by exact (grow hw (by decide) (by decide) B_root B_d).1
  let V46 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift]
  have E45 : V45++[valStep (lower L (.fixed (.add 16 38))) q (10*w) V45]=V46 := by
    change V45++[pPosLift%2^(10*w)]=V45++[pPosLift]
    rw [Nat.mod_eq_of_lt (inc B_pPosLift (by decide : 5≤10))]
  have B_pPos : pPos<2^(5*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_pPosLift
  let V47 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos]
  have E46 : V46++[valStep (lower L (.fixed (.divmod false 49 .split))) q (10*w) V46]=V47 := by
    rfl
  have B_pNegShift : pNegShift<2^(4*w) := by exact (grow hw (by decide) (by decide) B_root B_m).1
  let V48 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift]
  have E47 : V47++[valStep (lower L (.fixed (.add 16 9))) q (10*w) V47]=V48 := by
    change V47++[pNegShift%2^(10*w)]=V47++[pNegShift]
    rw [Nat.mod_eq_of_lt (inc B_pNegShift (by decide : 4≤10))]
  have B_pNegMinus : pNegMinus<2^(4*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_pNegShift
  let V49 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus]
  have E48 : V48++[valStep (lower L (.fixed (.sub 51 38))) q (10*w) V48]=V49 := by
    rfl
  have B_pNeg : pNeg<2^(4*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_pNegMinus
  let V50 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg]
  have E49 : V49++[valStep (lower L (.fixed (.divmod false 52 .split))) q (10*w) V49]=V50 := by
    rfl
  have B_pLow : pLow<2^(5*w) := by change (if pPos < pNeg then pPos else pNeg)<_; split <;> first | exact inc B_pPos (by decide) | exact inc B_pNeg (by decide)
  let V51 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow]
  have E50 : V50++[valStep (lower L (.fixed (.cond 50 53 50 53))) q (10*w) V50]=V51 := by
    rfl
  have B_pHigh : pHigh<2^(5*w) := by change (if pPos < pNeg then pNeg else pPos)<_; split <;> first | exact inc B_pNeg (by decide) | exact inc B_pPos (by decide)
  let V52 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh]
  have E51 : V51++[valStep (lower L (.fixed (.cond 50 53 53 50))) q (10*w) V51]=V52 := by
    rfl
  have B_cPosLift : cPosLift<2^(6*w) := by exact (grow hw (by decide) (by decide) B_center B_d).1
  let V53 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift]
  have E52 : V52++[valStep (lower L (.fixed (.add 19 38))) q (10*w) V52]=V53 := by
    change V52++[cPosLift%2^(10*w)]=V52++[cPosLift]
    rw [Nat.mod_eq_of_lt (inc B_cPosLift (by decide : 6≤10))]
  have B_cPos : cPos<2^(6*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_cPosLift
  let V54 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos]
  have E53 : V53++[valStep (lower L (.fixed (.divmod false 56 .norm))) q (10*w) V53]=V54 := by
    rfl
  have B_cNegShift : cNegShift<2^(5*w) := by exact (grow hw (by decide) (by decide) B_center B_n).1
  let V55 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift]
  have E54 : V54++[valStep (lower L (.fixed (.add 19 10))) q (10*w) V54]=V55 := by
    change V54++[cNegShift%2^(10*w)]=V54++[cNegShift]
    rw [Nat.mod_eq_of_lt (inc B_cNegShift (by decide : 5≤10))]
  have B_cNegMinus : cNegMinus<2^(5*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_cNegShift
  let V56 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus]
  have E55 : V55++[valStep (lower L (.fixed (.sub 58 38))) q (10*w) V55]=V56 := by
    rfl
  have B_cNeg : cNeg<2^(5*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_cNegMinus
  let V57 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg]
  have E56 : V56++[valStep (lower L (.fixed (.divmod false 59 .norm))) q (10*w) V56]=V57 := by
    rfl
  have B_cLow : cLow<2^(6*w) := by change (if cPos < cNeg then cPos else cNeg)<_; split <;> first | exact inc B_cPos (by decide) | exact inc B_cNeg (by decide)
  let V58 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow]
  have E57 : V57++[valStep (lower L (.fixed (.cond 57 60 57 60))) q (10*w) V57]=V58 := by
    rfl
  have B_cHigh : cHigh<2^(6*w) := by change (if cPos < cNeg then cNeg else cPos)<_; split <;> first | exact inc B_cNeg (by decide) | exact inc B_cPos (by decide)
  let V59 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh]
  have E58 : V58++[valStep (lower L (.fixed (.cond 57 60 60 57))) q (10*w) V58]=V59 := by
    rfl
  have B_pDistinct : pDistinct<2^(1*w) := by change (if pLow < pHigh then one else zero)<_; split <;> first | exact inc B_one (by decide) | exact inc B_zero (by decide)
  let V60 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct]
  have E59 : V59++[valStep (lower L (.fixed (.cond 54 55 5 4))) q (10*w) V59]=V60 := by
    rfl
  have B_pSum : pSum<2^(10*w) := by exact (grow hw (by decide) (by decide) B_pLow B_pHigh).1
  let V61 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum]
  have E60 : V60++[valStep (lower L (.fixed (.add 54 55))) q (10*w) V60]=V61 := by
    change V60++[pSum%2^(10*w)]=V60++[pSum]
    rw [Nat.mod_eq_of_lt (inc B_pSum (by decide : 10≤10))]
  have B_pG : pG<2^(10*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_pSum
  let V62 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG]
  have E61 : V61++[valStep (lower L (.fixed (.divmod false 64 .split))) q (10*w) V61]=V62 := by
    rfl
  have B_pGoodGDown : pGoodGDown<2^(1*w) := by change (if gamma < pG then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V63 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown]
  have E62 : V62++[valStep (lower L (.fixed (.cond 0 65 4 5))) q (10*w) V62]=V63 := by
    rfl
  have B_pGoodG : pGoodG<2^(1*w) := by change (if pG < gamma then zero else pGoodGDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_pGoodGDown (by decide)
  let V64 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG]
  have E63 : V63++[valStep (lower L (.fixed (.cond 65 0 4 66))) q (10*w) V63]=V64 := by
    rfl
  have B_pInverseShift : pInverseShift<2^(6*w) := by exact (grow hw (by decide) (by decide) B_pLow B_m).1
  let V65 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift]
  have E64 : V64++[valStep (lower L (.fixed (.add 54 9))) q (10*w) V64]=V65 := by
    change V64++[pInverseShift%2^(10*w)]=V64++[pInverseShift]
    rw [Nat.mod_eq_of_lt (inc B_pInverseShift (by decide : 6≤10))]
  have B_pInverseMinus : pInverseMinus<2^(6*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_pInverseShift
  let V66 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus]
  have E65 : V65++[valStep (lower L (.fixed (.sub 68 16))) q (10*w) V65]=V66 := by
    rfl
  have B_pInversePlus : pInversePlus<2^(6*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_pInverseMinus
  let V67 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus]
  have E66 : V66++[valStep (lower L (.fixed (.divmod false 69 .split))) q (10*w) V66]=V67 := by
    rfl
  have B_pInverseRevShift : pInverseRevShift<2^(4*w) := by exact (grow hw (by decide) (by decide) B_root B_m).1
  let V68 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift]
  have E67 : V67++[valStep (lower L (.fixed (.add 16 9))) q (10*w) V67]=V68 := by
    change V67++[pInverseRevShift%2^(10*w)]=V67++[pInverseRevShift]
    rw [Nat.mod_eq_of_lt (inc B_pInverseRevShift (by decide : 4≤10))]
  have B_pInverseRevMinus : pInverseRevMinus<2^(4*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_pInverseRevShift
  let V69 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus]
  have E68 : V68++[valStep (lower L (.fixed (.sub 71 54))) q (10*w) V68]=V69 := by
    rfl
  have B_pInverseRev : pInverseRev<2^(4*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_pInverseRevMinus
  let V70 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev]
  have E69 : V69++[valStep (lower L (.fixed (.divmod false 72 .split))) q (10*w) V69]=V70 := by
    rfl
  have B_pInverseMin : pInverseMin<2^(6*w) := by change (if pInversePlus < pInverseRev then pInversePlus else pInverseRev)<_; split <;> first | exact inc B_pInversePlus (by decide) | exact inc B_pInverseRev (by decide)
  let V71 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin]
  have E70 : V70++[valStep (lower L (.fixed (.cond 70 73 70 73))) q (10*w) V70]=V71 := by
    rfl
  have B_pInverseLess : pInverseLess<2^(6*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_pInverseMin
  let V72 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess]
  have E71 : V71++[valStep (lower L (.fixed (.sub 74 5))) q (10*w) V71]=V72 := by
    rfl
  have B_pInverse : pInverse<2^(6*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_pInverseLess
  let V73 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse]
  have E72 : V72++[valStep (lower L (.rankMod 75)) q (10*w) V72]=V73 := by
    rfl
  have B_pGoodJDown : pGoodJDown<2^(1*w) := by change (if j < pInverse then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V74 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown]
  have E73 : V73++[valStep (lower L (.fixed (.cond 37 76 4 5))) q (10*w) V73]=V74 := by
    rfl
  have B_pGoodJ : pGoodJ<2^(1*w) := by change (if pInverse < j then zero else pGoodJDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_pGoodJDown (by decide)
  let V75 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ]
  have E74 : V74++[valStep (lower L (.fixed (.cond 76 37 4 77))) q (10*w) V74]=V75 := by
    rfl
  have B_pGood1 : pGood1<2^(1*w) := by change (if zero < pDistinct then pGoodG else zero)<_; split <;> first | exact inc B_pGoodG (by decide) | exact inc B_zero (by decide)
  let V76 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1]
  have E75 : V75++[valStep (lower L (.fixed (.cond 4 63 67 4))) q (10*w) V75]=V76 := by
    rfl
  have B_pOK : pOK<2^(1*w) := by change (if zero < pGood1 then pGoodJ else zero)<_; split <;> first | exact inc B_pGoodJ (by decide) | exact inc B_zero (by decide)
  let V77 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK]
  have E76 : V76++[valStep (lower L (.fixed (.cond 4 79 78 4))) q (10*w) V76]=V77 := by
    rfl
  have B_cScaled : cScaled<2^(7*w) := by exact (grow hw (by decide) (by decide) B_m B_cLow).2
  let V78 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled]
  have E77 : V77++[valStep (lower L (.fixed (.mul 9 61))) q (10*w) V77]=V78 := by
    change V77++[cScaled%2^(10*w)]=V77++[cScaled]
    rw [Nat.mod_eq_of_lt (inc B_cScaled (by decide : 7≤10))]
  have B_cLabel : cLabel<2^(8*w) := by exact (grow hw (by decide) (by decide) B_gamma B_cScaled).1
  let V79 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel]
  have E78 : V78++[valStep (lower L (.fixed (.add 0 81))) q (10*w) V78]=V79 := by
    change V78++[cLabel%2^(10*w)]=V78++[cLabel]
    rw [Nat.mod_eq_of_lt (inc B_cLabel (by decide : 8≤10))]
  have B_cModN : cModN<2^(8*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_cLabel
  let V80 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN]
  have E79 : V79++[valStep (lower L (.fixed (.divmod false 82 .norm))) q (10*w) V79]=V80 := by
    rfl
  have B_cRegular : cRegular<2^(1*w) := by change (if zero < cModN then one else zero)<_; split <;> first | exact inc B_one (by decide) | exact inc B_zero (by decide)
  let V81 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular]
  have E80 : V80++[valStep (lower L (.fixed (.cond 4 83 5 4))) q (10*w) V80]=V81 := by
    rfl
  have B_cFrobRaw : cFrobRaw<2^(9*w) := by exact (grow hw (by decide) (by decide) B_qWord B_cLabel).2
  let V82 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw]
  have E81 : V81++[valStep (lower L (.fixed (.mul 11 82))) q (10*w) V81]=V82 := by
    change V81++[cFrobRaw%2^(10*w)]=V81++[cFrobRaw]
    rw [Nat.mod_eq_of_lt (inc B_cFrobRaw (by decide : 9≤10))]
  have B_cFrob : cFrob<2^(9*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_cFrobRaw
  let V83 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob]
  have E82 : V82++[valStep (lower L (.fixed (.divmod false 85 .squareMinusOne))) q (10*w) V82]=V83 := by
    rfl
  have B_cCanon : cCanon<2^(1*w) := by change (if cFrob < cLabel then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V84 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon]
  have E83 : V83++[valStep (lower L (.fixed (.cond 86 82 4 5))) q (10*w) V83]=V84 := by
    rfl
  have B_cG : cG<2^(8*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_cLabel
  let V85 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG]
  have E84 : V84++[valStep (lower L (.fixed (.divmod false 82 .split))) q (10*w) V84]=V85 := by
    rfl
  have B_cGoodGDown : cGoodGDown<2^(1*w) := by change (if gamma < cG then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V86 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown]
  have E85 : V85++[valStep (lower L (.fixed (.cond 0 88 4 5))) q (10*w) V85]=V86 := by
    rfl
  have B_cGoodG : cGoodG<2^(1*w) := by change (if cG < gamma then zero else cGoodGDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_cGoodGDown (by decide)
  let V87 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG]
  have E86 : V86++[valStep (lower L (.fixed (.cond 88 0 4 89))) q (10*w) V86]=V87 := by
    rfl
  have B_cT : cT<2^(8*w) := by exact lt_of_le_of_lt (Nat.div_le_self _ _) B_cLabel
  let V88 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT]
  have E87 : V87++[valStep (lower L (.fixed (.divmod true 82 .split))) q (10*w) V87]=V88 := by
    rfl
  have B_cInverseShift : cInverseShift<2^(9*w) := by exact (grow hw (by decide) (by decide) B_cT B_n).1
  let V89 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift]
  have E88 : V88++[valStep (lower L (.fixed (.add 91 10))) q (10*w) V88]=V89 := by
    change V88++[cInverseShift%2^(10*w)]=V88++[cInverseShift]
    rw [Nat.mod_eq_of_lt (inc B_cInverseShift (by decide : 9≤10))]
  have B_cInverseMinus : cInverseMinus<2^(9*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_cInverseShift
  let V90 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus]
  have E89 : V89++[valStep (lower L (.fixed (.sub 92 19))) q (10*w) V89]=V90 := by
    rfl
  have B_cInversePlus : cInversePlus<2^(9*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_cInverseMinus
  let V91 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus]
  have E90 : V90++[valStep (lower L (.fixed (.divmod false 93 .norm))) q (10*w) V90]=V91 := by
    rfl
  have B_cInverseRevShift : cInverseRevShift<2^(5*w) := by exact (grow hw (by decide) (by decide) B_center B_n).1
  let V92 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift]
  have E91 : V91++[valStep (lower L (.fixed (.add 19 10))) q (10*w) V91]=V92 := by
    change V91++[cInverseRevShift%2^(10*w)]=V91++[cInverseRevShift]
    rw [Nat.mod_eq_of_lt (inc B_cInverseRevShift (by decide : 5≤10))]
  have B_cInverseRevMinus : cInverseRevMinus<2^(5*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_cInverseRevShift
  let V93 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus]
  have E92 : V92++[valStep (lower L (.fixed (.sub 95 91))) q (10*w) V92]=V93 := by
    rfl
  have B_cInverseRev : cInverseRev<2^(5*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_cInverseRevMinus
  let V94 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev]
  have E93 : V93++[valStep (lower L (.fixed (.divmod false 96 .norm))) q (10*w) V93]=V94 := by
    rfl
  have B_cInverseMin : cInverseMin<2^(9*w) := by change (if cInversePlus < cInverseRev then cInversePlus else cInverseRev)<_; split <;> first | exact inc B_cInversePlus (by decide) | exact inc B_cInverseRev (by decide)
  let V95 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin]
  have E94 : V94++[valStep (lower L (.fixed (.cond 94 97 94 97))) q (10*w) V94]=V95 := by
    rfl
  have B_cInverseLess : cInverseLess<2^(9*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_cInverseMin
  let V96 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess]
  have E95 : V95++[valStep (lower L (.fixed (.sub 98 5))) q (10*w) V95]=V96 := by
    rfl
  have B_cInverse : cInverse<2^(9*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_cInverseLess
  let V97 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse]
  have E96 : V96++[valStep (lower L (.rankMod 99)) q (10*w) V96]=V97 := by
    rfl
  have B_cGoodJDown : cGoodJDown<2^(1*w) := by change (if j < cInverse then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V98 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown]
  have E97 : V97++[valStep (lower L (.fixed (.cond 37 100 4 5))) q (10*w) V97]=V98 := by
    rfl
  have B_cGoodJ : cGoodJ<2^(1*w) := by change (if cInverse < j then zero else cGoodJDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_cGoodJDown (by decide)
  let V99 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ]
  have E98 : V98++[valStep (lower L (.fixed (.cond 100 37 4 101))) q (10*w) V98]=V99 := by
    rfl
  have B_cGood1 : cGood1<2^(1*w) := by change (if zero < cRegular then cCanon else zero)<_; split <;> first | exact inc B_cCanon (by decide) | exact inc B_zero (by decide)
  let V100 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1]
  have E99 : V99++[valStep (lower L (.fixed (.cond 4 84 87 4))) q (10*w) V99]=V100 := by
    rfl
  have B_cGood2 : cGood2<2^(1*w) := by change (if zero < cGoodG then cGoodJ else zero)<_; split <;> first | exact inc B_cGoodJ (by decide) | exact inc B_zero (by decide)
  let V101 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2]
  have E100 : V100++[valStep (lower L (.fixed (.cond 4 90 102 4))) q (10*w) V100]=V101 := by
    rfl
  have B_cOK : cOK<2^(1*w) := by change (if zero < cGood1 then cGood2 else zero)<_; split <;> first | exact inc B_cGood2 (by decide) | exact inc B_zero (by decide)
  let V102 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK]
  have E101 : V101++[valStep (lower L (.fixed (.cond 4 103 104 4))) q (10*w) V101]=V102 := by
    rfl
  have B_rowOKPC : rowOKPC<2^(1*w) := by change (if zero < isPS then pOK else cOK)<_; split <;> first | exact inc B_pOK (by decide) | exact inc B_cOK (by decide)
  let V103 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC]
  have E102 : V102++[valStep (lower L (.fixed (.cond 4 25 80 105))) q (10*w) V102]=V103 := by
    rfl
  have B_rowOKOther : rowOKOther<2^(1*w) := by change (if zero < isOther then stOK else rowOKPC)<_; split <;> first | exact inc B_stOK (by decide) | exact inc B_rowOKPC (by decide)
  let V104 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther]
  have E103 : V103++[valStep (lower L (.fixed (.cond 4 27 48 106))) q (10*w) V103]=V104 := by
    rfl
  have B_rowOKSt : rowOKSt<2^(1*w) := by change (if zero < isOwn then one else rowOKOther)<_; split <;> first | exact inc B_one (by decide) | exact inc B_rowOKOther (by decide)
  let V105 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt]
  have E104 : V104++[valStep (lower L (.fixed (.cond 4 23 5 107))) q (10*w) V104]=V105 := by
    rfl
  have B_rowOK : rowOK<2^(1*w) := by change (if zero < isDet then one else rowOKSt)<_; split <;> first | exact inc B_one (by decide) | exact inc B_rowOKSt (by decide)
  let V106 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK]
  have E105 : V105++[valStep (lower L (.fixed (.cond 4 21 5 108))) q (10*w) V105]=V106 := by
    rfl
  have B_valid : valid<2^(1*w) := by change (if zero < sourceOK then rowOK else zero)<_; split <;> first | exact inc B_rowOK (by decide) | exact inc B_zero (by decide)
  let V107 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid]
  have E106 : V106++[valStep (lower L (.fixed (.cond 4 36 109 4))) q (10*w) V106]=V107 := by
    rfl
  have B_repTagPC : repTagPC<2^(1*w) := by change (if zero < isPS then two else three)<_; split <;> first | exact inc B_two (by decide) | exact inc B_three (by decide)
  let V108 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC]
  have E107 : V107++[valStep (lower L (.fixed (.cond 4 25 6 7))) q (10*w) V107]=V108 := by
    rfl
  have B_repTagOther : repTagOther<2^(1*w) := by change (if zero < isOther then one else repTagPC)<_; split <;> first | exact inc B_one (by decide) | exact inc B_repTagPC (by decide)
  let V109 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther]
  have E108 : V108++[valStep (lower L (.fixed (.cond 4 27 5 111))) q (10*w) V108]=V109 := by
    rfl
  have B_repTagSt : repTagSt<2^(1*w) := by change (if zero < isOwn then one else repTagOther)<_; split <;> first | exact inc B_one (by decide) | exact inc B_repTagOther (by decide)
  let V110 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt]
  have E109 : V109++[valStep (lower L (.fixed (.cond 4 23 5 112))) q (10*w) V109]=V110 := by
    rfl
  have B_repTag : repTag<2^(1*w) := by change (if zero < isDet then zero else repTagSt)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_repTagSt (by decide)
  let V111 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag]
  have E110 : V110++[valStep (lower L (.fixed (.cond 4 21 4 113))) q (10*w) V110]=V111 := by
    rfl
  have B_repXPC : repXPC<2^(8*w) := by change (if zero < isPS then pLow else cLabel)<_; split <;> first | exact inc B_pLow (by decide) | exact inc B_cLabel (by decide)
  let V112 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag, repXPC]
  have E111 : V111++[valStep (lower L (.fixed (.cond 4 25 54 82))) q (10*w) V111]=V112 := by
    rfl
  have B_repXOther : repXOther<2^(8*w) := by change (if zero < isOther then stRoot else repXPC)<_; split <;> first | exact inc B_stRoot (by decide) | exact inc B_repXPC (by decide)
  let V113 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag, repXPC, repXOther]
  have E112 : V112++[valStep (lower L (.fixed (.cond 4 27 41 115))) q (10*w) V112]=V113 := by
    rfl
  have B_repXSt : repXSt<2^(8*w) := by change (if zero < isOwn then root else repXOther)<_; split <;> first | exact inc B_root (by decide) | exact inc B_repXOther (by decide)
  let V114 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag, repXPC, repXOther, repXSt]
  have E113 : V113++[valStep (lower L (.fixed (.cond 4 23 16 116))) q (10*w) V113]=V114 := by
    rfl
  have B_repX : repX<2^(8*w) := by change (if zero < isDet then root else repXSt)<_; split <;> first | exact inc B_root (by decide) | exact inc B_repXSt (by decide)
  let V115 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag, repXPC, repXOther, repXSt, repX]
  have E114 : V114++[valStep (lower L (.fixed (.cond 4 21 16 117))) q (10*w) V114]=V115 := by
    rfl
  have B_repYPC : repYPC<2^(5*w) := by change (if zero < isPS then pHigh else zero)<_; split <;> first | exact inc B_pHigh (by decide) | exact inc B_zero (by decide)
  let V116 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag, repXPC, repXOther, repXSt, repX, repYPC]
  have E115 : V115++[valStep (lower L (.fixed (.cond 4 25 55 4))) q (10*w) V115]=V116 := by
    rfl
  have B_repYOther : repYOther<2^(5*w) := by change (if zero < isOther then zero else repYPC)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_repYPC (by decide)
  let V117 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag, repXPC, repXOther, repXSt, repX, repYPC, repYOther]
  have E116 : V116++[valStep (lower L (.fixed (.cond 4 27 4 119))) q (10*w) V116]=V117 := by
    rfl
  have B_repYSt : repYSt<2^(5*w) := by change (if zero < isOwn then zero else repYOther)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_repYOther (by decide)
  let V118 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag, repXPC, repXOther, repXSt, repX, repYPC, repYOther, repYSt]
  have E117 : V117++[valStep (lower L (.fixed (.cond 4 23 4 120))) q (10*w) V117]=V118 := by
    rfl
  have B_repY : repY<2^(5*w) := by change (if zero < isDet then zero else repYSt)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_repYSt (by decide)
  let V119 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag, repXPC, repXOther, repXSt, repX, repYPC, repYOther, repYSt, repY]
  have E118 : V118++[valStep (lower L (.fixed (.cond 4 21 4 121))) q (10*w) V118]=V119 := by
    rfl
  have B_tagOut : tagOut<2^(1*w) := by change (if zero < valid then repTag else zero)<_; split <;> first | exact inc B_repTag (by decide) | exact inc B_zero (by decide)
  let V120 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag, repXPC, repXOther, repXSt, repX, repYPC, repYOther, repYSt, repY, tagOut]
  have E119 : V119++[valStep (lower L (.fixed (.cond 4 110 114 4))) q (10*w) V119]=V120 := by
    rfl
  have B_xOut : xOut<2^(8*w) := by change (if zero < valid then repX else zero)<_; split <;> first | exact inc B_repX (by decide) | exact inc B_zero (by decide)
  let V121 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag, repXPC, repXOther, repXSt, repX, repYPC, repYOther, repYSt, repY, tagOut, xOut]
  have E120 : V120++[valStep (lower L (.fixed (.cond 4 110 118 4))) q (10*w) V120]=V121 := by
    rfl
  have B_yOut : yOut<2^(5*w) := by change (if zero < valid then repY else zero)<_; split <;> first | exact inc B_repY (by decide) | exact inc B_zero (by decide)
  let V122 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, isOtherDown, isOther, gcheck, rootOKDown, rootOK, carryOKDown, carryOK, coinOKDown, coinOK, rootActive, sourceOK, j, d, halfM, stLift, stRoot, stTwo, stG, stOKGDown, stOKG, stSameDown, stSame, stOK, pPosLift, pPos, pNegShift, pNegMinus, pNeg, pLow, pHigh, cPosLift, cPos, cNegShift, cNegMinus, cNeg, cLow, cHigh, pDistinct, pSum, pG, pGoodGDown, pGoodG, pInverseShift, pInverseMinus, pInversePlus, pInverseRevShift, pInverseRevMinus, pInverseRev, pInverseMin, pInverseLess, pInverse, pGoodJDown, pGoodJ, pGood1, pOK, cScaled, cLabel, cModN, cRegular, cFrobRaw, cFrob, cCanon, cG, cGoodGDown, cGoodG, cT, cInverseShift, cInverseMinus, cInversePlus, cInverseRevShift, cInverseRevMinus, cInverseRev, cInverseMin, cInverseLess, cInverse, cGoodJDown, cGoodJ, cGood1, cGood2, cOK, rowOKPC, rowOKOther, rowOKSt, rowOK, valid, repTagPC, repTagOther, repTagSt, repTag, repXPC, repXOther, repXSt, repX, repYPC, repYOther, repYSt, repY, tagOut, xOut, yOut]
  have E121 : V121++[valStep (lower L (.fixed (.cond 4 110 122 4))) q (10*w) V121]=V122 := by
    rfl
  let O122 : List Step := []
  have H122 : outputs forwardOutputs (valProg q (10*w) O122 V122) 0=forwardNat b q L gamma typeTag param coinBit := by rfl
  let O121 := lower L (.fixed (.cond 4 110 122 4))::O122
  have H121 : outputs forwardOutputs (valProg q (10*w) O121 V121) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E121 H122
  let O120 := lower L (.fixed (.cond 4 110 118 4))::O121
  have H120 : outputs forwardOutputs (valProg q (10*w) O120 V120) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E120 H121
  let O119 := lower L (.fixed (.cond 4 110 114 4))::O120
  have H119 : outputs forwardOutputs (valProg q (10*w) O119 V119) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E119 H120
  let O118 := lower L (.fixed (.cond 4 21 4 121))::O119
  have H118 : outputs forwardOutputs (valProg q (10*w) O118 V118) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E118 H119
  let O117 := lower L (.fixed (.cond 4 23 4 120))::O118
  have H117 : outputs forwardOutputs (valProg q (10*w) O117 V117) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E117 H118
  let O116 := lower L (.fixed (.cond 4 27 4 119))::O117
  have H116 : outputs forwardOutputs (valProg q (10*w) O116 V116) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E116 H117
  let O115 := lower L (.fixed (.cond 4 25 55 4))::O116
  have H115 : outputs forwardOutputs (valProg q (10*w) O115 V115) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E115 H116
  let O114 := lower L (.fixed (.cond 4 21 16 117))::O115
  have H114 : outputs forwardOutputs (valProg q (10*w) O114 V114) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E114 H115
  let O113 := lower L (.fixed (.cond 4 23 16 116))::O114
  have H113 : outputs forwardOutputs (valProg q (10*w) O113 V113) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E113 H114
  let O112 := lower L (.fixed (.cond 4 27 41 115))::O113
  have H112 : outputs forwardOutputs (valProg q (10*w) O112 V112) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E112 H113
  let O111 := lower L (.fixed (.cond 4 25 54 82))::O112
  have H111 : outputs forwardOutputs (valProg q (10*w) O111 V111) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E111 H112
  let O110 := lower L (.fixed (.cond 4 21 4 113))::O111
  have H110 : outputs forwardOutputs (valProg q (10*w) O110 V110) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E110 H111
  let O109 := lower L (.fixed (.cond 4 23 5 112))::O110
  have H109 : outputs forwardOutputs (valProg q (10*w) O109 V109) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E109 H110
  let O108 := lower L (.fixed (.cond 4 27 5 111))::O109
  have H108 : outputs forwardOutputs (valProg q (10*w) O108 V108) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E108 H109
  let O107 := lower L (.fixed (.cond 4 25 6 7))::O108
  have H107 : outputs forwardOutputs (valProg q (10*w) O107 V107) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E107 H108
  let O106 := lower L (.fixed (.cond 4 36 109 4))::O107
  have H106 : outputs forwardOutputs (valProg q (10*w) O106 V106) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E106 H107
  let O105 := lower L (.fixed (.cond 4 21 5 108))::O106
  have H105 : outputs forwardOutputs (valProg q (10*w) O105 V105) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E105 H106
  let O104 := lower L (.fixed (.cond 4 23 5 107))::O105
  have H104 : outputs forwardOutputs (valProg q (10*w) O104 V104) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E104 H105
  let O103 := lower L (.fixed (.cond 4 27 48 106))::O104
  have H103 : outputs forwardOutputs (valProg q (10*w) O103 V103) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E103 H104
  let O102 := lower L (.fixed (.cond 4 25 80 105))::O103
  have H102 : outputs forwardOutputs (valProg q (10*w) O102 V102) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E102 H103
  let O101 := lower L (.fixed (.cond 4 103 104 4))::O102
  have H101 : outputs forwardOutputs (valProg q (10*w) O101 V101) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E101 H102
  let O100 := lower L (.fixed (.cond 4 90 102 4))::O101
  have H100 : outputs forwardOutputs (valProg q (10*w) O100 V100) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E100 H101
  let O99 := lower L (.fixed (.cond 4 84 87 4))::O100
  have H99 : outputs forwardOutputs (valProg q (10*w) O99 V99) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E99 H100
  let O98 := lower L (.fixed (.cond 100 37 4 101))::O99
  have H98 : outputs forwardOutputs (valProg q (10*w) O98 V98) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E98 H99
  let O97 := lower L (.fixed (.cond 37 100 4 5))::O98
  have H97 : outputs forwardOutputs (valProg q (10*w) O97 V97) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E97 H98
  let O96 := lower L (.rankMod 99)::O97
  have H96 : outputs forwardOutputs (valProg q (10*w) O96 V96) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E96 H97
  let O95 := lower L (.fixed (.sub 98 5))::O96
  have H95 : outputs forwardOutputs (valProg q (10*w) O95 V95) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E95 H96
  let O94 := lower L (.fixed (.cond 94 97 94 97))::O95
  have H94 : outputs forwardOutputs (valProg q (10*w) O94 V94) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E94 H95
  let O93 := lower L (.fixed (.divmod false 96 .norm))::O94
  have H93 : outputs forwardOutputs (valProg q (10*w) O93 V93) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E93 H94
  let O92 := lower L (.fixed (.sub 95 91))::O93
  have H92 : outputs forwardOutputs (valProg q (10*w) O92 V92) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E92 H93
  let O91 := lower L (.fixed (.add 19 10))::O92
  have H91 : outputs forwardOutputs (valProg q (10*w) O91 V91) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E91 H92
  let O90 := lower L (.fixed (.divmod false 93 .norm))::O91
  have H90 : outputs forwardOutputs (valProg q (10*w) O90 V90) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E90 H91
  let O89 := lower L (.fixed (.sub 92 19))::O90
  have H89 : outputs forwardOutputs (valProg q (10*w) O89 V89) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E89 H90
  let O88 := lower L (.fixed (.add 91 10))::O89
  have H88 : outputs forwardOutputs (valProg q (10*w) O88 V88) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E88 H89
  let O87 := lower L (.fixed (.divmod true 82 .split))::O88
  have H87 : outputs forwardOutputs (valProg q (10*w) O87 V87) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E87 H88
  let O86 := lower L (.fixed (.cond 88 0 4 89))::O87
  have H86 : outputs forwardOutputs (valProg q (10*w) O86 V86) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E86 H87
  let O85 := lower L (.fixed (.cond 0 88 4 5))::O86
  have H85 : outputs forwardOutputs (valProg q (10*w) O85 V85) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E85 H86
  let O84 := lower L (.fixed (.divmod false 82 .split))::O85
  have H84 : outputs forwardOutputs (valProg q (10*w) O84 V84) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E84 H85
  let O83 := lower L (.fixed (.cond 86 82 4 5))::O84
  have H83 : outputs forwardOutputs (valProg q (10*w) O83 V83) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E83 H84
  let O82 := lower L (.fixed (.divmod false 85 .squareMinusOne))::O83
  have H82 : outputs forwardOutputs (valProg q (10*w) O82 V82) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E82 H83
  let O81 := lower L (.fixed (.mul 11 82))::O82
  have H81 : outputs forwardOutputs (valProg q (10*w) O81 V81) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E81 H82
  let O80 := lower L (.fixed (.cond 4 83 5 4))::O81
  have H80 : outputs forwardOutputs (valProg q (10*w) O80 V80) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E80 H81
  let O79 := lower L (.fixed (.divmod false 82 .norm))::O80
  have H79 : outputs forwardOutputs (valProg q (10*w) O79 V79) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E79 H80
  let O78 := lower L (.fixed (.add 0 81))::O79
  have H78 : outputs forwardOutputs (valProg q (10*w) O78 V78) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E78 H79
  let O77 := lower L (.fixed (.mul 9 61))::O78
  have H77 : outputs forwardOutputs (valProg q (10*w) O77 V77) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E77 H78
  let O76 := lower L (.fixed (.cond 4 79 78 4))::O77
  have H76 : outputs forwardOutputs (valProg q (10*w) O76 V76) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E76 H77
  let O75 := lower L (.fixed (.cond 4 63 67 4))::O76
  have H75 : outputs forwardOutputs (valProg q (10*w) O75 V75) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E75 H76
  let O74 := lower L (.fixed (.cond 76 37 4 77))::O75
  have H74 : outputs forwardOutputs (valProg q (10*w) O74 V74) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E74 H75
  let O73 := lower L (.fixed (.cond 37 76 4 5))::O74
  have H73 : outputs forwardOutputs (valProg q (10*w) O73 V73) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E73 H74
  let O72 := lower L (.rankMod 75)::O73
  have H72 : outputs forwardOutputs (valProg q (10*w) O72 V72) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E72 H73
  let O71 := lower L (.fixed (.sub 74 5))::O72
  have H71 : outputs forwardOutputs (valProg q (10*w) O71 V71) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E71 H72
  let O70 := lower L (.fixed (.cond 70 73 70 73))::O71
  have H70 : outputs forwardOutputs (valProg q (10*w) O70 V70) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E70 H71
  let O69 := lower L (.fixed (.divmod false 72 .split))::O70
  have H69 : outputs forwardOutputs (valProg q (10*w) O69 V69) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E69 H70
  let O68 := lower L (.fixed (.sub 71 54))::O69
  have H68 : outputs forwardOutputs (valProg q (10*w) O68 V68) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E68 H69
  let O67 := lower L (.fixed (.add 16 9))::O68
  have H67 : outputs forwardOutputs (valProg q (10*w) O67 V67) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E67 H68
  let O66 := lower L (.fixed (.divmod false 69 .split))::O67
  have H66 : outputs forwardOutputs (valProg q (10*w) O66 V66) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E66 H67
  let O65 := lower L (.fixed (.sub 68 16))::O66
  have H65 : outputs forwardOutputs (valProg q (10*w) O65 V65) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E65 H66
  let O64 := lower L (.fixed (.add 54 9))::O65
  have H64 : outputs forwardOutputs (valProg q (10*w) O64 V64) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E64 H65
  let O63 := lower L (.fixed (.cond 65 0 4 66))::O64
  have H63 : outputs forwardOutputs (valProg q (10*w) O63 V63) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E63 H64
  let O62 := lower L (.fixed (.cond 0 65 4 5))::O63
  have H62 : outputs forwardOutputs (valProg q (10*w) O62 V62) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E62 H63
  let O61 := lower L (.fixed (.divmod false 64 .split))::O62
  have H61 : outputs forwardOutputs (valProg q (10*w) O61 V61) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E61 H62
  let O60 := lower L (.fixed (.add 54 55))::O61
  have H60 : outputs forwardOutputs (valProg q (10*w) O60 V60) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E60 H61
  let O59 := lower L (.fixed (.cond 54 55 5 4))::O60
  have H59 : outputs forwardOutputs (valProg q (10*w) O59 V59) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E59 H60
  let O58 := lower L (.fixed (.cond 57 60 60 57))::O59
  have H58 : outputs forwardOutputs (valProg q (10*w) O58 V58) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E58 H59
  let O57 := lower L (.fixed (.cond 57 60 57 60))::O58
  have H57 : outputs forwardOutputs (valProg q (10*w) O57 V57) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E57 H58
  let O56 := lower L (.fixed (.divmod false 59 .norm))::O57
  have H56 : outputs forwardOutputs (valProg q (10*w) O56 V56) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E56 H57
  let O55 := lower L (.fixed (.sub 58 38))::O56
  have H55 : outputs forwardOutputs (valProg q (10*w) O55 V55) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E55 H56
  let O54 := lower L (.fixed (.add 19 10))::O55
  have H54 : outputs forwardOutputs (valProg q (10*w) O54 V54) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E54 H55
  let O53 := lower L (.fixed (.divmod false 56 .norm))::O54
  have H53 : outputs forwardOutputs (valProg q (10*w) O53 V53) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E53 H54
  let O52 := lower L (.fixed (.add 19 38))::O53
  have H52 : outputs forwardOutputs (valProg q (10*w) O52 V52) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E52 H53
  let O51 := lower L (.fixed (.cond 50 53 53 50))::O52
  have H51 : outputs forwardOutputs (valProg q (10*w) O51 V51) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E51 H52
  let O50 := lower L (.fixed (.cond 50 53 50 53))::O51
  have H50 : outputs forwardOutputs (valProg q (10*w) O50 V50) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E50 H51
  let O49 := lower L (.fixed (.divmod false 52 .split))::O50
  have H49 : outputs forwardOutputs (valProg q (10*w) O49 V49) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E49 H50
  let O48 := lower L (.fixed (.sub 51 38))::O49
  have H48 : outputs forwardOutputs (valProg q (10*w) O48 V48) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E48 H49
  let O47 := lower L (.fixed (.add 16 9))::O48
  have H47 : outputs forwardOutputs (valProg q (10*w) O47 V47) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E47 H48
  let O46 := lower L (.fixed (.divmod false 49 .split))::O47
  have H46 : outputs forwardOutputs (valProg q (10*w) O46 V46) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E46 H47
  let O45 := lower L (.fixed (.add 16 38))::O46
  have H45 : outputs forwardOutputs (valProg q (10*w) O45 V45) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E45 H46
  let O44 := lower L (.fixed (.cond 4 47 4 45))::O45
  have H44 : outputs forwardOutputs (valProg q (10*w) O44 V44) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E44 H45
  let O43 := lower L (.fixed (.cond 41 16 4 46))::O44
  have H43 : outputs forwardOutputs (valProg q (10*w) O43 V43) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E43 H44
  let O42 := lower L (.fixed (.cond 16 41 4 5))::O43
  have H42 : outputs forwardOutputs (valProg q (10*w) O42 V42) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E42 H43
  let O41 := lower L (.fixed (.cond 43 0 4 44))::O42
  have H41 : outputs forwardOutputs (valProg q (10*w) O41 V41) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E41 H42
  let O40 := lower L (.fixed (.cond 0 43 4 5))::O41
  have H40 : outputs forwardOutputs (valProg q (10*w) O40 V40) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E40 H41
  let O39 := lower L (.fixed (.divmod false 42 .split))::O40
  have H39 : outputs forwardOutputs (valProg q (10*w) O39 V39) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E39 H40
  let O38 := lower L (.fixed (.add 41 41))::O39
  have H38 : outputs forwardOutputs (valProg q (10*w) O38 V38) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E38 H39
  let O37 := lower L (.fixed (.divmod false 40 .split))::O38
  have H37 : outputs forwardOutputs (valProg q (10*w) O37 V37) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E37 H38
  let O36 := lower L (.fixed (.add 16 39))::O37
  have H36 : outputs forwardOutputs (valProg q (10*w) O36 V36) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E36 H37
  let O35 := lower L (.fixed (.divmod true 9 (.num 2)))::O36
  have H35 : outputs forwardOutputs (valProg q (10*w) O35 V35) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E35 H36
  let O34 := lower L (.fixed (.add 37 5))::O35
  have H34 : outputs forwardOutputs (valProg q (10*w) O34 V34) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E34 H35
  let O33 := lower L (.rankMod 2)::O34
  have H33 : outputs forwardOutputs (valProg q (10*w) O33 V33) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E33 H34
  let O32 := lower L (.fixed (.cond 4 35 34 4))::O33
  have H32 : outputs forwardOutputs (valProg q (10*w) O32 V32) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E32 H33
  let O31 := lower L (.fixed (.cond 4 30 32 4))::O32
  have H31 : outputs forwardOutputs (valProg q (10*w) O31 V31) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E31 H32
  let O30 := lower L (.fixed (.cond 3 4 4 33))::O31
  have H30 : outputs forwardOutputs (valProg q (10*w) O30 V30) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E30 H31
  let O29 := lower L (.fixed (.cond 4 3 4 5))::O30
  have H29 : outputs forwardOutputs (valProg q (10*w) O29 V29) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E29 H30
  let O28 := lower L (.fixed (.cond 18 12 4 31))::O29
  have H28 : outputs forwardOutputs (valProg q (10*w) O28 V28) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E28 H29
  let O27 := lower L (.fixed (.cond 12 18 4 5))::O28
  have H27 : outputs forwardOutputs (valProg q (10*w) O27 V27) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E27 H28
  let O26 := lower L (.fixed (.cond 28 0 4 29))::O27
  have H26 : outputs forwardOutputs (valProg q (10*w) O26 V26) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E26 H27
  let O25 := lower L (.fixed (.cond 0 28 4 5))::O26
  have H25 : outputs forwardOutputs (valProg q (10*w) O25 V25) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E25 H26
  let O24 := lower L (.fixed (.divmod false 17 .split))::O25
  have H24 : outputs forwardOutputs (valProg q (10*w) O24 V24) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E24 H25
  let O23 := lower L (.fixed (.cond 1 8 4 26))::O24
  have H23 : outputs forwardOutputs (valProg q (10*w) O23 V23) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E23 H24
  let O22 := lower L (.fixed (.cond 8 1 4 5))::O23
  have H22 : outputs forwardOutputs (valProg q (10*w) O22 V22) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E22 H23
  let O21 := lower L (.fixed (.cond 1 6 4 24))::O22
  have H21 : outputs forwardOutputs (valProg q (10*w) O21 V21) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E21 H22
  let O20 := lower L (.fixed (.cond 6 1 4 5))::O21
  have H20 : outputs forwardOutputs (valProg q (10*w) O20 V20) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E20 H21
  let O19 := lower L (.fixed (.cond 1 5 4 22))::O20
  have H19 : outputs forwardOutputs (valProg q (10*w) O19 V19) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E19 H20
  let O18 := lower L (.fixed (.cond 5 1 4 5))::O19
  have H18 : outputs forwardOutputs (valProg q (10*w) O18 V18) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E18 H19
  let O17 := lower L (.fixed (.cond 1 4 4 20))::O18
  have H17 : outputs forwardOutputs (valProg q (10*w) O17 V17) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E17 H18
  let O16 := lower L (.fixed (.cond 4 1 4 5))::O17
  have H16 : outputs forwardOutputs (valProg q (10*w) O16 V16) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E16 H17
  let O15 := lower L (.fixed (.add 16 18))::O16
  have H15 : outputs forwardOutputs (valProg q (10*w) O15 V15) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E15 H16
  let O14 := lower L (.fixed (.cond 17 9 4 5))::O15
  have H14 : outputs forwardOutputs (valProg q (10*w) O14 V14) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E14 H15
  let O13 := lower L (.fixed (.add 16 16))::O14
  have H13 : outputs forwardOutputs (valProg q (10*w) O13 V13) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E13 H14
  let O12 := lower L (.fixed (.divmod false 15 .split))::O13
  have H12 : outputs forwardOutputs (valProg q (10*w) O12 V12) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E12 H13
  let O11 := lower L (.fixed (.divmod true 14 (.num 2)))::O12
  have H11 : outputs forwardOutputs (valProg q (10*w) O11 V11) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E11 H12
  let O10 := lower L (.fixed (.add 0 13))::O11
  have H10 : outputs forwardOutputs (valProg q (10*w) O10 V10) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E10 H11
  let O9 := lower L (.fixed (.mul 9 12))::O10
  have H9 : outputs forwardOutputs (valProg q (10*w) O9 V9) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E9 H10
  let O8 := lower L (.fixed (.lit (.num b.toNat)))::O9
  have H8 : outputs forwardOutputs (valProg q (10*w) O8 V8) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E8 H9
  let O7 := lower L (.fixed (.lit .order))::O8
  have H7 : outputs forwardOutputs (valProg q (10*w) O7 V7) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E7 H8
  let O6 := lower L (.fixed (.lit .norm))::O7
  have H6 : outputs forwardOutputs (valProg q (10*w) O6 V6) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E6 H7
  let O5 := lower L (.fixed (.lit .split))::O6
  have H5 : outputs forwardOutputs (valProg q (10*w) O5 V5) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E5 H6
  let O4 := lower L (.fixed (.lit (.num 4)))::O5
  have H4 : outputs forwardOutputs (valProg q (10*w) O4 V4) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E4 H5
  let O3 := lower L (.fixed (.lit (.num 3)))::O4
  have H3 : outputs forwardOutputs (valProg q (10*w) O3 V3) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E3 H4
  let O2 := lower L (.fixed (.lit (.num 2)))::O3
  have H2 : outputs forwardOutputs (valProg q (10*w) O2 V2) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E2 H3
  let O1 := lower L (.fixed (.lit (.num 1)))::O2
  have H1 : outputs forwardOutputs (valProg q (10*w) O1 V1) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E1 H2
  let O0 := lower L (.fixed (.lit (.num 0)))::O1
  have H0 : outputs forwardOutputs (valProg q (10*w) O0 V0) 0=forwardNat b q L gamma typeTag param coinBit := step_continue E0 H1
  exact H0

end ShuffleKernel
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open SortToolbox SortToolbox.Engine
namespace ShuffleKernel

def backwardOps (b : Bool) : List Op :=
  [.fixed (.lit (.num 0)),
   .fixed (.lit (.num 1)),
   .fixed (.lit (.num 2)),
   .fixed (.lit (.num 3)),
   .fixed (.lit (.num 4)),
   .fixed (.lit .split),
   .fixed (.lit .norm),
   .fixed (.lit .order),
   .fixed (.lit (.num b.toNat)),
   .fixed (.mul 9 12),
   .fixed (.add 0 13),
   .fixed (.divmod true 14 (.num 2)),
   .fixed (.divmod false 15 .split),
   .fixed (.add 16 16),
   .fixed (.cond 17 9 4 5),
   .fixed (.add 16 18),
   .fixed (.cond 4 1 4 5),
   .fixed (.cond 1 4 4 20),
   .fixed (.cond 5 1 4 5),
   .fixed (.cond 1 5 4 22),
   .fixed (.cond 6 1 4 5),
   .fixed (.cond 1 6 4 24),
   .fixed (.cond 16 2 4 5),
   .fixed (.cond 2 16 4 26),
   .fixed (.cond 4 27 5 8),
   .fixed (.add 2 9),
   .fixed (.sub 29 16),
   .fixed (.divmod false 30 .split),
   .fixed (.add 16 9),
   .fixed (.sub 32 2),
   .fixed (.divmod false 33 .split),
   .fixed (.cond 31 34 31 34),
   .fixed (.sub 35 5),
   .rankMod 36,
   .fixed (.divmod true 2 .split),
   .fixed (.add 38 10),
   .fixed (.sub 39 19),
   .fixed (.divmod false 40 .norm),
   .fixed (.add 19 10),
   .fixed (.sub 42 38),
   .fixed (.divmod false 43 .norm),
   .fixed (.cond 41 44 41 44),
   .fixed (.sub 45 5),
   .rankMod 46,
   .fixed (.cond 4 25 6 7),
   .fixed (.cond 4 23 28 48),
   .fixed (.cond 4 21 4 49),
   .fixed (.cond 4 25 37 47),
   .fixed (.cond 4 23 4 51),
   .fixed (.cond 4 21 4 52)]

def backwardOutputs : List ℕ := [50, 53, 4, 4]

def backwardNat (b : Bool) (q L gamma typeTag param coinBit : ℕ) : List ℕ :=
  let zero := 0
  let one := 1
  let two := 2
  let three := 3
  let four := 4
  let m := q-1
  let n := q+1
  let qWord := q
  let carryBit := b.toNat
  let rootShift := m*carryBit
  let rootFull := gamma+rootShift
  let rootHalf := rootFull/2
  let root := rootHalf%(q-1)
  let twiceRoot := root+root
  let carryVal := if twiceRoot < m then zero else one
  let center := root+carryVal
  let isDetDown := if zero< typeTag then zero else one
  let isDet := if typeTag< zero then zero else isDetDown
  let isOwnDown := if one< typeTag then zero else one
  let isOwn := if typeTag< one then zero else isOwnDown
  let isPSDown := if two< typeTag then zero else one
  let isPS := if typeTag< two then zero else isPSDown
  let stEqualDown := if root< param then zero else one
  let stEqual := if param< root then zero else stEqualDown
  let stTag := if zero< stEqual then one else four
  let principalShift := param+m
  let principalMinus := principalShift-root
  let principalPlus := principalMinus%(q-1)
  let principalRevShift := root+m
  let principalRevMinus := principalRevShift-param
  let principalRev := principalRevMinus%(q-1)
  let principalMin := if principalPlus< principalRev then principalPlus else principalRev
  let principalLess := principalMin-one
  let principal := principalLess%L
  let fiber := param/(q-1)
  let cuspidalShift := fiber+n
  let cuspidalMinus := cuspidalShift-center
  let cuspidalPlus := cuspidalMinus%(q+1)
  let cuspidalRevShift := center+n
  let cuspidalRevMinus := cuspidalRevShift-fiber
  let cuspidalRev := cuspidalRevMinus%(q+1)
  let cuspidalMin := if cuspidalPlus< cuspidalRev then cuspidalPlus else cuspidalRev
  let cuspidalLess := cuspidalMin-one
  let cuspidal := cuspidalLess%L
  let tagPC := if zero< isPS then two else three
  let tagSt := if zero< isOwn then stTag else tagPC
  let srcTag := if zero< isDet then zero else tagSt
  let rankPC := if zero< isPS then principal else cuspidal
  let rankSt := if zero< isOwn then zero else rankPC
  let srcRank := if zero< isDet then zero else rankSt
  [srcTag, srcRank, zero, zero]

lemma backward_eval (b : Bool) (q L w gamma typeTag param coinBit : ℕ) (hq : 2< q) (hR : q*q≤2^w)
    (hL : 0< L) (hLu : L≤ q-2) (hg : gamma<2^w) (ht : typeTag<2^w) (hx : param<2^w) (hc : coinBit<2^w) :
    outputs backwardOutputs (valProg q (10*w) ((backwardOps b).map (lower L)) [gamma,typeTag,param,coinBit]) 0=
      backwardNat b q L gamma typeTag param coinBit := by
  have hh : 4<2^w := by nlinarith
  have hw : 0< w := by by_contra hu; rw [show w=0 by omega] at hh; omega
  let zero := 0
  let one := 1
  let two := 2
  let three := 3
  let four := 4
  let m := q-1
  let n := q+1
  let qWord := q
  let carryBit := b.toNat
  let rootShift := m*carryBit
  let rootFull := gamma+rootShift
  let rootHalf := rootFull/2
  let root := rootHalf%(q-1)
  let twiceRoot := root+root
  let carryVal := if twiceRoot < m then zero else one
  let center := root+carryVal
  let isDetDown := if zero< typeTag then zero else one
  let isDet := if typeTag< zero then zero else isDetDown
  let isOwnDown := if one< typeTag then zero else one
  let isOwn := if typeTag< one then zero else isOwnDown
  let isPSDown := if two< typeTag then zero else one
  let isPS := if typeTag< two then zero else isPSDown
  let stEqualDown := if root< param then zero else one
  let stEqual := if param< root then zero else stEqualDown
  let stTag := if zero< stEqual then one else four
  let principalShift := param+m
  let principalMinus := principalShift-root
  let principalPlus := principalMinus%(q-1)
  let principalRevShift := root+m
  let principalRevMinus := principalRevShift-param
  let principalRev := principalRevMinus%(q-1)
  let principalMin := if principalPlus< principalRev then principalPlus else principalRev
  let principalLess := principalMin-one
  let principal := principalLess%L
  let fiber := param/(q-1)
  let cuspidalShift := fiber+n
  let cuspidalMinus := cuspidalShift-center
  let cuspidalPlus := cuspidalMinus%(q+1)
  let cuspidalRevShift := center+n
  let cuspidalRevMinus := cuspidalRevShift-fiber
  let cuspidalRev := cuspidalRevMinus%(q+1)
  let cuspidalMin := if cuspidalPlus< cuspidalRev then cuspidalPlus else cuspidalRev
  let cuspidalLess := cuspidalMin-one
  let cuspidal := cuspidalLess%L
  let tagPC := if zero< isPS then two else three
  let tagSt := if zero< isOwn then stTag else tagPC
  let srcTag := if zero< isDet then zero else tagSt
  let rankPC := if zero< isPS then principal else cuspidal
  let rankSt := if zero< isOwn then zero else rankPC
  let srcRank := if zero< isDet then zero else rankSt
  have B_gamma : gamma<2^(1*w) := by simpa using hg
  have B_typeTag : typeTag<2^(1*w) := by simpa using ht
  have B_param : param<2^(1*w) := by simpa using hx
  have B_coinBit : coinBit<2^(1*w) := by simpa using hc
  let V0 : List ℕ := [gamma,typeTag,param,coinBit]
  have B_zero : zero<2^(1*w) := by rw [Nat.one_mul]; change (0) < 2^w; omega
  let V1 : List ℕ := [gamma, typeTag, param, coinBit, zero]
  have E0 : V0++[valStep (lower L (.fixed (.lit (.num 0)))) q (10*w) V0]=V1 := by
    change V0++[zero%2^(10*w)]=V0++[zero]
    rw [Nat.mod_eq_of_lt (inc B_zero (by decide : 1≤10))]
  have B_one : one<2^(1*w) := by rw [Nat.one_mul]; change (1) < 2^w; omega
  let V2 : List ℕ := [gamma, typeTag, param, coinBit, zero, one]
  have E1 : V1++[valStep (lower L (.fixed (.lit (.num 1)))) q (10*w) V1]=V2 := by
    change V1++[one%2^(10*w)]=V1++[one]
    rw [Nat.mod_eq_of_lt (inc B_one (by decide : 1≤10))]
  have B_two : two<2^(1*w) := by rw [Nat.one_mul]; change (2) < 2^w; omega
  let V3 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two]
  have E2 : V2++[valStep (lower L (.fixed (.lit (.num 2)))) q (10*w) V2]=V3 := by
    change V2++[two%2^(10*w)]=V2++[two]
    rw [Nat.mod_eq_of_lt (inc B_two (by decide : 1≤10))]
  have B_three : three<2^(1*w) := by rw [Nat.one_mul]; change (3) < 2^w; omega
  let V4 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three]
  have E3 : V3++[valStep (lower L (.fixed (.lit (.num 3)))) q (10*w) V3]=V4 := by
    change V3++[three%2^(10*w)]=V3++[three]
    rw [Nat.mod_eq_of_lt (inc B_three (by decide : 1≤10))]
  have B_four : four<2^(1*w) := by rw [Nat.one_mul]; change (4) < 2^w; omega
  let V5 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four]
  have E4 : V4++[valStep (lower L (.fixed (.lit (.num 4)))) q (10*w) V4]=V5 := by
    change V4++[four%2^(10*w)]=V4++[four]
    rw [Nat.mod_eq_of_lt (inc B_four (by decide : 1≤10))]
  have B_m : m<2^(1*w) := by rw [Nat.one_mul]; change (q-1) < 2^w; exact (Nat.sub_le q 1).trans_lt (by nlinarith only [hq,hR])
  let V6 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m]
  have E5 : V5++[valStep (lower L (.fixed (.lit .split))) q (10*w) V5]=V6 := by
    change V5++[m%2^(10*w)]=V5++[m]
    rw [Nat.mod_eq_of_lt (inc B_m (by decide : 1≤10))]
  have B_n : n<2^(1*w) := by rw [Nat.one_mul]; change (q+1) < 2^w; nlinarith only [hR,hq]
  let V7 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n]
  have E6 : V6++[valStep (lower L (.fixed (.lit .norm))) q (10*w) V6]=V7 := by
    change V6++[n%2^(10*w)]=V6++[n]
    rw [Nat.mod_eq_of_lt (inc B_n (by decide : 1≤10))]
  have B_qWord : qWord<2^(1*w) := by rw [Nat.one_mul]; change (q) < 2^w; nlinarith only [hR,hq]
  let V8 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord]
  have E7 : V7++[valStep (lower L (.fixed (.lit .order))) q (10*w) V7]=V8 := by
    change V7++[qWord%2^(10*w)]=V7++[qWord]
    rw [Nat.mod_eq_of_lt (inc B_qWord (by decide : 1≤10))]
  have B_carryBit : carryBit<2^(1*w) := by rw [Nat.one_mul]; change (b.toNat) < 2^w; cases b <;> simp <;> omega
  let V9 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit]
  have E8 : V8++[valStep (lower L (.fixed (.lit (.num b.toNat)))) q (10*w) V8]=V9 := by
    change V8++[carryBit%2^(10*w)]=V8++[carryBit]
    rw [Nat.mod_eq_of_lt (inc B_carryBit (by decide : 1≤10))]
  have B_rootShift : rootShift<2^(2*w) := by exact (grow hw (by decide) (by decide) B_m B_carryBit).2
  let V10 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift]
  have E9 : V9++[valStep (lower L (.fixed (.mul 9 12))) q (10*w) V9]=V10 := by
    change V9++[rootShift%2^(10*w)]=V9++[rootShift]
    rw [Nat.mod_eq_of_lt (inc B_rootShift (by decide : 2≤10))]
  have B_rootFull : rootFull<2^(3*w) := by exact (grow hw (by decide) (by decide) B_gamma B_rootShift).1
  let V11 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull]
  have E10 : V10++[valStep (lower L (.fixed (.add 0 13))) q (10*w) V10]=V11 := by
    change V10++[rootFull%2^(10*w)]=V10++[rootFull]
    rw [Nat.mod_eq_of_lt (inc B_rootFull (by decide : 3≤10))]
  have B_rootHalf : rootHalf<2^(3*w) := by exact lt_of_le_of_lt (Nat.div_le_self _ _) B_rootFull
  let V12 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf]
  have E11 : V11++[valStep (lower L (.fixed (.divmod true 14 (.num 2)))) q (10*w) V11]=V12 := by
    rfl
  have B_root : root<2^(3*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_rootHalf
  let V13 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root]
  have E12 : V12++[valStep (lower L (.fixed (.divmod false 15 .split))) q (10*w) V12]=V13 := by
    rfl
  have B_twiceRoot : twiceRoot<2^(6*w) := by exact (grow hw (by decide) (by decide) B_root B_root).1
  let V14 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot]
  have E13 : V13++[valStep (lower L (.fixed (.add 16 16))) q (10*w) V13]=V14 := by
    change V13++[twiceRoot%2^(10*w)]=V13++[twiceRoot]
    rw [Nat.mod_eq_of_lt (inc B_twiceRoot (by decide : 6≤10))]
  have B_carryVal : carryVal<2^(1*w) := by change (if twiceRoot < m then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V15 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal]
  have E14 : V14++[valStep (lower L (.fixed (.cond 17 9 4 5))) q (10*w) V14]=V15 := by
    rfl
  have B_center : center<2^(4*w) := by exact (grow hw (by decide) (by decide) B_root B_carryVal).1
  let V16 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center]
  have E15 : V15++[valStep (lower L (.fixed (.add 16 18))) q (10*w) V15]=V16 := by
    change V15++[center%2^(10*w)]=V15++[center]
    rw [Nat.mod_eq_of_lt (inc B_center (by decide : 4≤10))]
  have B_isDetDown : isDetDown<2^(1*w) := by change (if zero < typeTag then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V17 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown]
  have E16 : V16++[valStep (lower L (.fixed (.cond 4 1 4 5))) q (10*w) V16]=V17 := by
    rfl
  have B_isDet : isDet<2^(1*w) := by change (if typeTag < zero then zero else isDetDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_isDetDown (by decide)
  let V18 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet]
  have E17 : V17++[valStep (lower L (.fixed (.cond 1 4 4 20))) q (10*w) V17]=V18 := by
    rfl
  have B_isOwnDown : isOwnDown<2^(1*w) := by change (if one < typeTag then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V19 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown]
  have E18 : V18++[valStep (lower L (.fixed (.cond 5 1 4 5))) q (10*w) V18]=V19 := by
    rfl
  have B_isOwn : isOwn<2^(1*w) := by change (if typeTag < one then zero else isOwnDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_isOwnDown (by decide)
  let V20 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn]
  have E19 : V19++[valStep (lower L (.fixed (.cond 1 5 4 22))) q (10*w) V19]=V20 := by
    rfl
  have B_isPSDown : isPSDown<2^(1*w) := by change (if two < typeTag then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V21 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown]
  have E20 : V20++[valStep (lower L (.fixed (.cond 6 1 4 5))) q (10*w) V20]=V21 := by
    rfl
  have B_isPS : isPS<2^(1*w) := by change (if typeTag < two then zero else isPSDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_isPSDown (by decide)
  let V22 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS]
  have E21 : V21++[valStep (lower L (.fixed (.cond 1 6 4 24))) q (10*w) V21]=V22 := by
    rfl
  have B_stEqualDown : stEqualDown<2^(1*w) := by change (if root < param then zero else one)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_one (by decide)
  let V23 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown]
  have E22 : V22++[valStep (lower L (.fixed (.cond 16 2 4 5))) q (10*w) V22]=V23 := by
    rfl
  have B_stEqual : stEqual<2^(1*w) := by change (if param < root then zero else stEqualDown)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_stEqualDown (by decide)
  let V24 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual]
  have E23 : V23++[valStep (lower L (.fixed (.cond 2 16 4 26))) q (10*w) V23]=V24 := by
    rfl
  have B_stTag : stTag<2^(1*w) := by change (if zero < stEqual then one else four)<_; split <;> first | exact inc B_one (by decide) | exact inc B_four (by decide)
  let V25 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag]
  have E24 : V24++[valStep (lower L (.fixed (.cond 4 27 5 8))) q (10*w) V24]=V25 := by
    rfl
  have B_principalShift : principalShift<2^(2*w) := by exact (grow hw (by decide) (by decide) B_param B_m).1
  let V26 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift]
  have E25 : V25++[valStep (lower L (.fixed (.add 2 9))) q (10*w) V25]=V26 := by
    change V25++[principalShift%2^(10*w)]=V25++[principalShift]
    rw [Nat.mod_eq_of_lt (inc B_principalShift (by decide : 2≤10))]
  have B_principalMinus : principalMinus<2^(2*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_principalShift
  let V27 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus]
  have E26 : V26++[valStep (lower L (.fixed (.sub 29 16))) q (10*w) V26]=V27 := by
    rfl
  have B_principalPlus : principalPlus<2^(2*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_principalMinus
  let V28 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus]
  have E27 : V27++[valStep (lower L (.fixed (.divmod false 30 .split))) q (10*w) V27]=V28 := by
    rfl
  have B_principalRevShift : principalRevShift<2^(4*w) := by exact (grow hw (by decide) (by decide) B_root B_m).1
  let V29 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift]
  have E28 : V28++[valStep (lower L (.fixed (.add 16 9))) q (10*w) V28]=V29 := by
    change V28++[principalRevShift%2^(10*w)]=V28++[principalRevShift]
    rw [Nat.mod_eq_of_lt (inc B_principalRevShift (by decide : 4≤10))]
  have B_principalRevMinus : principalRevMinus<2^(4*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_principalRevShift
  let V30 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus]
  have E29 : V29++[valStep (lower L (.fixed (.sub 32 2))) q (10*w) V29]=V30 := by
    rfl
  have B_principalRev : principalRev<2^(4*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_principalRevMinus
  let V31 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev]
  have E30 : V30++[valStep (lower L (.fixed (.divmod false 33 .split))) q (10*w) V30]=V31 := by
    rfl
  have B_principalMin : principalMin<2^(4*w) := by change (if principalPlus < principalRev then principalPlus else principalRev)<_; split <;> first | exact inc B_principalPlus (by decide) | exact inc B_principalRev (by decide)
  let V32 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin]
  have E31 : V31++[valStep (lower L (.fixed (.cond 31 34 31 34))) q (10*w) V31]=V32 := by
    rfl
  have B_principalLess : principalLess<2^(4*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_principalMin
  let V33 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess]
  have E32 : V32++[valStep (lower L (.fixed (.sub 35 5))) q (10*w) V32]=V33 := by
    rfl
  have B_principal : principal<2^(4*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_principalLess
  let V34 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal]
  have E33 : V33++[valStep (lower L (.rankMod 36)) q (10*w) V33]=V34 := by
    rfl
  have B_fiber : fiber<2^(1*w) := by exact lt_of_le_of_lt (Nat.div_le_self _ _) B_param
  let V35 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber]
  have E34 : V34++[valStep (lower L (.fixed (.divmod true 2 .split))) q (10*w) V34]=V35 := by
    rfl
  have B_cuspidalShift : cuspidalShift<2^(2*w) := by exact (grow hw (by decide) (by decide) B_fiber B_n).1
  let V36 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift]
  have E35 : V35++[valStep (lower L (.fixed (.add 38 10))) q (10*w) V35]=V36 := by
    change V35++[cuspidalShift%2^(10*w)]=V35++[cuspidalShift]
    rw [Nat.mod_eq_of_lt (inc B_cuspidalShift (by decide : 2≤10))]
  have B_cuspidalMinus : cuspidalMinus<2^(2*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_cuspidalShift
  let V37 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus]
  have E36 : V36++[valStep (lower L (.fixed (.sub 39 19))) q (10*w) V36]=V37 := by
    rfl
  have B_cuspidalPlus : cuspidalPlus<2^(2*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_cuspidalMinus
  let V38 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus]
  have E37 : V37++[valStep (lower L (.fixed (.divmod false 40 .norm))) q (10*w) V37]=V38 := by
    rfl
  have B_cuspidalRevShift : cuspidalRevShift<2^(5*w) := by exact (grow hw (by decide) (by decide) B_center B_n).1
  let V39 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift]
  have E38 : V38++[valStep (lower L (.fixed (.add 19 10))) q (10*w) V38]=V39 := by
    change V38++[cuspidalRevShift%2^(10*w)]=V38++[cuspidalRevShift]
    rw [Nat.mod_eq_of_lt (inc B_cuspidalRevShift (by decide : 5≤10))]
  have B_cuspidalRevMinus : cuspidalRevMinus<2^(5*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_cuspidalRevShift
  let V40 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift, cuspidalRevMinus]
  have E39 : V39++[valStep (lower L (.fixed (.sub 42 38))) q (10*w) V39]=V40 := by
    rfl
  have B_cuspidalRev : cuspidalRev<2^(5*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_cuspidalRevMinus
  let V41 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift, cuspidalRevMinus, cuspidalRev]
  have E40 : V40++[valStep (lower L (.fixed (.divmod false 43 .norm))) q (10*w) V40]=V41 := by
    rfl
  have B_cuspidalMin : cuspidalMin<2^(5*w) := by change (if cuspidalPlus < cuspidalRev then cuspidalPlus else cuspidalRev)<_; split <;> first | exact inc B_cuspidalPlus (by decide) | exact inc B_cuspidalRev (by decide)
  let V42 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift, cuspidalRevMinus, cuspidalRev, cuspidalMin]
  have E41 : V41++[valStep (lower L (.fixed (.cond 41 44 41 44))) q (10*w) V41]=V42 := by
    rfl
  have B_cuspidalLess : cuspidalLess<2^(5*w) := by exact lt_of_le_of_lt (Nat.sub_le _ _) B_cuspidalMin
  let V43 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift, cuspidalRevMinus, cuspidalRev, cuspidalMin, cuspidalLess]
  have E42 : V42++[valStep (lower L (.fixed (.sub 45 5))) q (10*w) V42]=V43 := by
    rfl
  have B_cuspidal : cuspidal<2^(5*w) := by exact lt_of_le_of_lt (Nat.mod_le _ _) B_cuspidalLess
  let V44 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift, cuspidalRevMinus, cuspidalRev, cuspidalMin, cuspidalLess, cuspidal]
  have E43 : V43++[valStep (lower L (.rankMod 46)) q (10*w) V43]=V44 := by
    rfl
  have B_tagPC : tagPC<2^(1*w) := by change (if zero < isPS then two else three)<_; split <;> first | exact inc B_two (by decide) | exact inc B_three (by decide)
  let V45 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift, cuspidalRevMinus, cuspidalRev, cuspidalMin, cuspidalLess, cuspidal, tagPC]
  have E44 : V44++[valStep (lower L (.fixed (.cond 4 25 6 7))) q (10*w) V44]=V45 := by
    rfl
  have B_tagSt : tagSt<2^(1*w) := by change (if zero < isOwn then stTag else tagPC)<_; split <;> first | exact inc B_stTag (by decide) | exact inc B_tagPC (by decide)
  let V46 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift, cuspidalRevMinus, cuspidalRev, cuspidalMin, cuspidalLess, cuspidal, tagPC, tagSt]
  have E45 : V45++[valStep (lower L (.fixed (.cond 4 23 28 48))) q (10*w) V45]=V46 := by
    rfl
  have B_srcTag : srcTag<2^(1*w) := by change (if zero < isDet then zero else tagSt)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_tagSt (by decide)
  let V47 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift, cuspidalRevMinus, cuspidalRev, cuspidalMin, cuspidalLess, cuspidal, tagPC, tagSt, srcTag]
  have E46 : V46++[valStep (lower L (.fixed (.cond 4 21 4 49))) q (10*w) V46]=V47 := by
    rfl
  have B_rankPC : rankPC<2^(5*w) := by change (if zero < isPS then principal else cuspidal)<_; split <;> first | exact inc B_principal (by decide) | exact inc B_cuspidal (by decide)
  let V48 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift, cuspidalRevMinus, cuspidalRev, cuspidalMin, cuspidalLess, cuspidal, tagPC, tagSt, srcTag, rankPC]
  have E47 : V47++[valStep (lower L (.fixed (.cond 4 25 37 47))) q (10*w) V47]=V48 := by
    rfl
  have B_rankSt : rankSt<2^(5*w) := by change (if zero < isOwn then zero else rankPC)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_rankPC (by decide)
  let V49 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift, cuspidalRevMinus, cuspidalRev, cuspidalMin, cuspidalLess, cuspidal, tagPC, tagSt, srcTag, rankPC, rankSt]
  have E48 : V48++[valStep (lower L (.fixed (.cond 4 23 4 51))) q (10*w) V48]=V49 := by
    rfl
  have B_srcRank : srcRank<2^(5*w) := by change (if zero < isDet then zero else rankSt)<_; split <;> first | exact inc B_zero (by decide) | exact inc B_rankSt (by decide)
  let V50 : List ℕ := [gamma, typeTag, param, coinBit, zero, one, two, three, four, m, n, qWord, carryBit, rootShift, rootFull, rootHalf, root, twiceRoot, carryVal, center, isDetDown, isDet, isOwnDown, isOwn, isPSDown, isPS, stEqualDown, stEqual, stTag, principalShift, principalMinus, principalPlus, principalRevShift, principalRevMinus, principalRev, principalMin, principalLess, principal, fiber, cuspidalShift, cuspidalMinus, cuspidalPlus, cuspidalRevShift, cuspidalRevMinus, cuspidalRev, cuspidalMin, cuspidalLess, cuspidal, tagPC, tagSt, srcTag, rankPC, rankSt, srcRank]
  have E49 : V49++[valStep (lower L (.fixed (.cond 4 21 4 52))) q (10*w) V49]=V50 := by
    rfl
  let O50 : List Step := []
  have H50 : outputs backwardOutputs (valProg q (10*w) O50 V50) 0=backwardNat b q L gamma typeTag param coinBit := by rfl
  let O49 := lower L (.fixed (.cond 4 21 4 52))::O50
  have H49 : outputs backwardOutputs (valProg q (10*w) O49 V49) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E49 H50
  let O48 := lower L (.fixed (.cond 4 23 4 51))::O49
  have H48 : outputs backwardOutputs (valProg q (10*w) O48 V48) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E48 H49
  let O47 := lower L (.fixed (.cond 4 25 37 47))::O48
  have H47 : outputs backwardOutputs (valProg q (10*w) O47 V47) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E47 H48
  let O46 := lower L (.fixed (.cond 4 21 4 49))::O47
  have H46 : outputs backwardOutputs (valProg q (10*w) O46 V46) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E46 H47
  let O45 := lower L (.fixed (.cond 4 23 28 48))::O46
  have H45 : outputs backwardOutputs (valProg q (10*w) O45 V45) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E45 H46
  let O44 := lower L (.fixed (.cond 4 25 6 7))::O45
  have H44 : outputs backwardOutputs (valProg q (10*w) O44 V44) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E44 H45
  let O43 := lower L (.rankMod 46)::O44
  have H43 : outputs backwardOutputs (valProg q (10*w) O43 V43) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E43 H44
  let O42 := lower L (.fixed (.sub 45 5))::O43
  have H42 : outputs backwardOutputs (valProg q (10*w) O42 V42) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E42 H43
  let O41 := lower L (.fixed (.cond 41 44 41 44))::O42
  have H41 : outputs backwardOutputs (valProg q (10*w) O41 V41) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E41 H42
  let O40 := lower L (.fixed (.divmod false 43 .norm))::O41
  have H40 : outputs backwardOutputs (valProg q (10*w) O40 V40) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E40 H41
  let O39 := lower L (.fixed (.sub 42 38))::O40
  have H39 : outputs backwardOutputs (valProg q (10*w) O39 V39) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E39 H40
  let O38 := lower L (.fixed (.add 19 10))::O39
  have H38 : outputs backwardOutputs (valProg q (10*w) O38 V38) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E38 H39
  let O37 := lower L (.fixed (.divmod false 40 .norm))::O38
  have H37 : outputs backwardOutputs (valProg q (10*w) O37 V37) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E37 H38
  let O36 := lower L (.fixed (.sub 39 19))::O37
  have H36 : outputs backwardOutputs (valProg q (10*w) O36 V36) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E36 H37
  let O35 := lower L (.fixed (.add 38 10))::O36
  have H35 : outputs backwardOutputs (valProg q (10*w) O35 V35) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E35 H36
  let O34 := lower L (.fixed (.divmod true 2 .split))::O35
  have H34 : outputs backwardOutputs (valProg q (10*w) O34 V34) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E34 H35
  let O33 := lower L (.rankMod 36)::O34
  have H33 : outputs backwardOutputs (valProg q (10*w) O33 V33) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E33 H34
  let O32 := lower L (.fixed (.sub 35 5))::O33
  have H32 : outputs backwardOutputs (valProg q (10*w) O32 V32) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E32 H33
  let O31 := lower L (.fixed (.cond 31 34 31 34))::O32
  have H31 : outputs backwardOutputs (valProg q (10*w) O31 V31) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E31 H32
  let O30 := lower L (.fixed (.divmod false 33 .split))::O31
  have H30 : outputs backwardOutputs (valProg q (10*w) O30 V30) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E30 H31
  let O29 := lower L (.fixed (.sub 32 2))::O30
  have H29 : outputs backwardOutputs (valProg q (10*w) O29 V29) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E29 H30
  let O28 := lower L (.fixed (.add 16 9))::O29
  have H28 : outputs backwardOutputs (valProg q (10*w) O28 V28) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E28 H29
  let O27 := lower L (.fixed (.divmod false 30 .split))::O28
  have H27 : outputs backwardOutputs (valProg q (10*w) O27 V27) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E27 H28
  let O26 := lower L (.fixed (.sub 29 16))::O27
  have H26 : outputs backwardOutputs (valProg q (10*w) O26 V26) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E26 H27
  let O25 := lower L (.fixed (.add 2 9))::O26
  have H25 : outputs backwardOutputs (valProg q (10*w) O25 V25) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E25 H26
  let O24 := lower L (.fixed (.cond 4 27 5 8))::O25
  have H24 : outputs backwardOutputs (valProg q (10*w) O24 V24) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E24 H25
  let O23 := lower L (.fixed (.cond 2 16 4 26))::O24
  have H23 : outputs backwardOutputs (valProg q (10*w) O23 V23) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E23 H24
  let O22 := lower L (.fixed (.cond 16 2 4 5))::O23
  have H22 : outputs backwardOutputs (valProg q (10*w) O22 V22) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E22 H23
  let O21 := lower L (.fixed (.cond 1 6 4 24))::O22
  have H21 : outputs backwardOutputs (valProg q (10*w) O21 V21) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E21 H22
  let O20 := lower L (.fixed (.cond 6 1 4 5))::O21
  have H20 : outputs backwardOutputs (valProg q (10*w) O20 V20) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E20 H21
  let O19 := lower L (.fixed (.cond 1 5 4 22))::O20
  have H19 : outputs backwardOutputs (valProg q (10*w) O19 V19) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E19 H20
  let O18 := lower L (.fixed (.cond 5 1 4 5))::O19
  have H18 : outputs backwardOutputs (valProg q (10*w) O18 V18) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E18 H19
  let O17 := lower L (.fixed (.cond 1 4 4 20))::O18
  have H17 : outputs backwardOutputs (valProg q (10*w) O17 V17) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E17 H18
  let O16 := lower L (.fixed (.cond 4 1 4 5))::O17
  have H16 : outputs backwardOutputs (valProg q (10*w) O16 V16) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E16 H17
  let O15 := lower L (.fixed (.add 16 18))::O16
  have H15 : outputs backwardOutputs (valProg q (10*w) O15 V15) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E15 H16
  let O14 := lower L (.fixed (.cond 17 9 4 5))::O15
  have H14 : outputs backwardOutputs (valProg q (10*w) O14 V14) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E14 H15
  let O13 := lower L (.fixed (.add 16 16))::O14
  have H13 : outputs backwardOutputs (valProg q (10*w) O13 V13) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E13 H14
  let O12 := lower L (.fixed (.divmod false 15 .split))::O13
  have H12 : outputs backwardOutputs (valProg q (10*w) O12 V12) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E12 H13
  let O11 := lower L (.fixed (.divmod true 14 (.num 2)))::O12
  have H11 : outputs backwardOutputs (valProg q (10*w) O11 V11) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E11 H12
  let O10 := lower L (.fixed (.add 0 13))::O11
  have H10 : outputs backwardOutputs (valProg q (10*w) O10 V10) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E10 H11
  let O9 := lower L (.fixed (.mul 9 12))::O10
  have H9 : outputs backwardOutputs (valProg q (10*w) O9 V9) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E9 H10
  let O8 := lower L (.fixed (.lit (.num b.toNat)))::O9
  have H8 : outputs backwardOutputs (valProg q (10*w) O8 V8) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E8 H9
  let O7 := lower L (.fixed (.lit .order))::O8
  have H7 : outputs backwardOutputs (valProg q (10*w) O7 V7) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E7 H8
  let O6 := lower L (.fixed (.lit .norm))::O7
  have H6 : outputs backwardOutputs (valProg q (10*w) O6 V6) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E6 H7
  let O5 := lower L (.fixed (.lit .split))::O6
  have H5 : outputs backwardOutputs (valProg q (10*w) O5 V5) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E5 H6
  let O4 := lower L (.fixed (.lit (.num 4)))::O5
  have H4 : outputs backwardOutputs (valProg q (10*w) O4 V4) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E4 H5
  let O3 := lower L (.fixed (.lit (.num 3)))::O4
  have H3 : outputs backwardOutputs (valProg q (10*w) O3 V3) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E3 H4
  let O2 := lower L (.fixed (.lit (.num 2)))::O3
  have H2 : outputs backwardOutputs (valProg q (10*w) O2 V2) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E2 H3
  let O1 := lower L (.fixed (.lit (.num 1)))::O2
  have H1 : outputs backwardOutputs (valProg q (10*w) O1 V1) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E1 H2
  let O0 := lower L (.fixed (.lit (.num 0)))::O1
  have H0 : outputs backwardOutputs (valProg q (10*w) O0 V0) 0=backwardNat b q L gamma typeTag param coinBit := step_continue E0 H1
  exact H0

end ShuffleKernel
end

set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
namespace ShuffleMeaning

def rootValue (q g : ℕ) (b : Bool) := ((g+(q-1)*b.toNat)/2)%(q-1)
def carry (q a : ℕ) := (decide (q-1≤2*a)).toNat
def dist (L n x a : ℕ) := (min ((x+n-a)%n) ((a+n-x)%n)-1)%L
def cyclicPlus (n a d : ℕ) := (a+d)%n
def cyclicMinus (n a d : ℕ) := (a+n-d)%n

lemma eq_indicator (a b : ℕ) : (if a<b then 0 else if b<a then 0 else 1)=(decide (a=b)).toNat := by
  by_cases h : a=b
  · subst b; simp
  · simp only [h,decide_false,Bool.toNat_false]; split_ifs <;> omega
lemma carry_form (q a : ℕ) : (if a+a<q-1 then 0 else 1)=carry q a := by
  unfold carry; by_cases h : q-1≤2*a
  · simp [h,show ¬a+a<q-1 by omega]
  · simp [h,show a+a<q-1 by omega]
lemma lt_bool (a : Bool) : 0<a.toNat ↔ a=true := by cases a <;> simp
lemma min_form (a b : ℕ) : (if a<b then a else b)=min a b := by split_ifs <;> omega
lemma max_form (a b : ℕ) : (if a<b then b else a)=max a b := by split_ifs <;> omega

lemma root_val (D : FieldData) (γ : D.Lab) (b : Bool) :
    (candidate D γ b).val=rootValue D.q γ.val b := ZMod.val_natCast _ _
lemma slot_nat (D : FieldData) (α : D.Lab) : (slot D α).toNat=carry D.q α.val := rfl
lemma doubled_val (D : FieldData) (α : D.Lab) :
    (2*α).val=(α.val+α.val)%(D.q-1) := by rw [two_mul,ZMod.val_add]
lemma rank_val (D : FieldData) (n x a : ℕ) : (rankOf D n x a).val=dist (rankCount D) n x a := rfl

lemma shift_pair {n : ℕ} [NeZero n] (a : ZMod n) (d : ℕ) (hd : d<n) :
    (a+(d:ZMod n)).val=cyclicPlus n a.val d ∧ (a-(d:ZMod n)).val=cyclicMinus n a.val d := by
  have hv : (d:ZMod n).val=d := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hd]
  exact ⟨by rw [ZMod.val_add,hv];rfl,by rw [←OfferOrbit.delta_val,hv];rfl⟩

lemma lift_val (D : FieldData) (γ : D.Lab) (t : ZMod (D.q+1)) :
    (liftFibre D γ t).val=γ.val+(D.q-1)*t.val := by
  have hg : γ.val<D.q-1 := ZMod.val_lt γ
  have ht := ZMod.val_lt t
  have hB := Nat.mul_le_mul_left (D.q-1) (show t.val+1≤D.q+1 by omega)
  rw [Nat.mul_add,Nat.mul_one] at hB
  have hl : γ.val+(D.q-1)*t.val<D.q^2-1 := by rw [OfferOrbit.ext_modulus D]; omega
  simp only [liftFibre,ZMod.val_natCast,Nat.mod_eq_of_lt hl]

lemma frob_mod (D : FieldData) (k : D.Lab2) : ((D.q:D.Lab2)*k).val=(D.q*k.val)%(D.q*D.q-1) := by
  rw [ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod]
  exact congrArg (fun n => (D.q*k.val)%(n-1)) (pow_two D.q)

def fields (D : FieldData) : Option (Out D) → List ℕ
  | some (.inl μ) => [D.irrFields μ 0,D.irrFields μ 1,D.irrFields μ 2,1]
  | _ => [0,0,0,0]

def result (ok : Prop) [Decidable ok] (t x y : ℕ) : List ℕ :=
  if ok then [t,x,y,1] else [0,0,0,0]

def backModel (q L g : ℕ) (b : Bool) (t x : ℕ) : List ℕ :=
  let a := rootValue q g b
  if t=0 then [0,0,0,0]
  else if t=1 then [if x=a then 1 else 4,0,0,0]
  else if t=2 then [2,dist L (q-1) x a,0,0]
  else [3,dist L (q+1) (x/(q-1)) (a+carry q a),0,0]

lemma backModel_spec (D : FieldData) (γ : D.Lab) (b : Bool) (u : Lane D) :
    backModel D.q (rankCount D) γ.val b (word D u 0) (word D u 1) =
      [tag D (backward D γ b u),idx D (backward D γ b u),0,0] := by
  simp only [backModel,backward,root_val,slot_nat]
  split_ifs <;> simp_all [tag,idx,root_val,slot_nat,rank_val]

def pData (q L g a j : ℕ) : List ℕ :=
  let x := cyclicPlus (q-1) a (j+1)
  let y := cyclicMinus (q-1) a (j+1)
  let lo := min x y
  let hi := max x y
  result (lo<hi ∧ (lo+hi)%(q-1)=g ∧ dist L (q-1) lo a=j) 2 lo hi

def cData (q L g a j : ℕ) : List ℕ :=
  let a' := a+carry q a
  let x := cyclicPlus (q+1) a' (j+1)
  let y := cyclicMinus (q+1) a' (j+1)
  let k := g+(q-1)*min x y
  result (k%(q+1)≠0 ∧ k≤(q*k)%(q*q-1) ∧ k%(q-1)=g ∧
    dist L (q+1) (k/(q-1)) a'=j) 3 k 0

def forModel (q L g : ℕ) (b : Bool) (t x c : ℕ) : List ℕ :=
  let a := rootValue q g b
  let j := x%L
  if (a+a)%(q-1)=g ∧ carry q a=b.toNat ∧ c=0 then
    if t=0 then [0,a,0,1]
    else if t=1 then [1,a,0,1]
    else if t=4 then
      let v := (a+(q-1)/2)%(q-1)
      result ((v+v)%(q-1)=g ∧ v≠a) 1 v 0
    else if t=2 then pData q L g a j else cData q L g a j
  else [0,0,0,0]

end ShuffleMeaning
end

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers ShuffleMeaning
namespace ShuffleKernel

lemma choose_truth (P : Prop) [Decidable P] (a : ℕ) : 0<(if P then a else 0) ↔ P ∧ 0<a := by
  by_cases h : P <;> simp [h]
lemma choose_ne (a b : ℕ) : 0<(if a<b then 0 else 1) ↔ b≤a := by
  by_cases h : a<b <;> simp [h,not_lt.mp,not_le.mpr]
lemma choose_false_truth (P : Prop) [Decidable P] (a : ℕ) : 0<(if P then 0 else a) ↔ ¬P ∧ 0<a := by
  by_cases h : P <;> simp [h]
lemma nzero (a : ℕ) : 0<a ↔ a≠0 := Nat.pos_iff_ne_zero

lemma backward_model (b : Bool) (q L g t x c : ℕ) : backwardNat b q L g t x c=backModel q L g b t x := by
  simp only [backwardNat,backModel,rootValue,carry_form,eq_indicator,min_form,ShuffleMeaning.dist,lt_bool,decide_eq_true_eq]
  by_cases h0 : t=0 <;> by_cases h1 : t=1 <;> by_cases h2 : t=2 <;> simp [h0,h1,h2] <;> split_ifs <;> simp_all [rootValue]

lemma forward_model (b : Bool) (q L g t x c : ℕ) : forwardNat b q L g t x c=forModel q L g b t x c := by
  let a := rootValue q g b
  let C := (a+a)%(q-1)=g ∧ carry q a=b.toNat ∧ c=0
  have C' : ((a+a)%(q-1)=g ∧ carry q a=b.toNat) ∧ c=0 ↔ C := by dsimp [C]; tauto
  simp only [forwardNat,forModel,show (g+(q-1)*b.toNat)/2%(q-1)=a from rfl,
    carry_form,eq_indicator,min_form,max_form,lt_bool,decide_eq_true_eq,choose_truth,choose_ne,
    choose_false_truth,zero_lt_one,and_true,C']
  change _ = if C then _ else _
  by_cases hC : C
  · simp only [hC,if_true,true_and]
    by_cases h0 : t=0
    · simp [h0,a]
    by_cases h1 : t=1
    · simp [h0,h1,a]
    by_cases h4 : t=4
    · simp only [h0,h1,h4,if_false,if_true,choose_false_truth,lt_bool,decide_eq_true_eq]
      unfold result
      split_ifs <;> simp_all [a] <;> tauto
    by_cases h2 : t=2
    · simp only [h0,h1,h4,h2,if_false,if_true,pData,result,ShuffleMeaning.dist,cyclicPlus,cyclicMinus,
        choose_truth,lt_bool,decide_eq_true_eq]
      split_ifs <;> simp_all [a] <;> tauto
    · simp only [h0,h1,h4,h2,if_false,cData,result,ShuffleMeaning.dist,cyclicPlus,cyclicMinus,
        choose_truth,lt_bool,decide_eq_true_eq,choose_ne]
      split_ifs <;> simp_all [a,Nat.pos_iff_ne_zero] <;> first | tauto | omega
  · simp [hC]

end ShuffleKernel
end

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers ShuffleMeaning
namespace ShuffleDecode

lemma rank_bound (D : FieldData) (hd : 2<D.q) (j : Rank D) : j.val+1<D.q-1 ∧ j.val+1<D.q+1 := by
  have h := (OfferBounds.count_bounds D hd).2.1
  have h' := j.isLt; omega

lemma principal_fields (D : FieldData) (γ α x y : D.Lab) (j : Rank D) :
    fields D ((principalRow D x y).filter (fun o => decide (sourceFor D γ α o=some (.inr (.inr (.inl j)))))) =
    let lo := min x.val y.val
    let hi := max x.val y.val
    result (lo<hi ∧ (lo+hi)%(D.q-1)=γ.val ∧ dist (rankCount D) (D.q-1) lo α.val=j.val) 2 lo hi := by
  have sum_iff (a b : D.Lab) : a+b=γ ↔ (a.val+b.val)%(D.q-1)=γ.val := by
    rw [←(ZMod.val_injective (D.q-1)).eq_iff,ZMod.val_add]
  have ord (a b : D.Lab) (h : a.val<b.val) :
      fields D ((some (.inl (.inr (.inr (.inl ⟨(a,b),h⟩))) : Out D)).filter
        (fun o => decide (sourceFor D γ α o=some (.inr (.inr (.inl j)))))) =
      result ((a.val+b.val)%(D.q-1)=γ.val ∧ dist (rankCount D) (D.q-1) a.val α.val=j.val) 2 a.val b.val := by
    by_cases hs : a+b=γ
    · have hs' := (sum_iff a b).mp hs
      by_cases hj : rankOf D (D.q-1) a.val α.val=j
      · have hj' : dist (rankCount D) (D.q-1) a.val α.val=j.val := congrArg Fin.val hj
        simp [Option.filter,sourceFor,hs,hj,fields,FieldData.irrFields,result,hs',hj']
      · have hj' : dist (rankCount D) (D.q-1) a.val α.val≠j.val := fun e => hj (Fin.ext e)
        simp [Option.filter,sourceFor,hs,hj,fields,result,hs',hj']
    · have hs' := mt (sum_iff a b).mpr hs
      simp [Option.filter,sourceFor,hs,fields,result,hs']
  dsimp only
  rcases lt_trichotomy x.val y.val with h|h|h
  · simp only [principalRow,dif_pos h,min_eq_left h.le,max_eq_right h.le,h,true_and]
    exact ord x y h
  · simp [principalRow,h,fields,result]
  · simp only [principalRow,dif_neg (not_lt_of_gt h),dif_pos h,min_eq_right h.le,max_eq_left h.le,h,true_and]
    exact ord y x h

lemma p_spec (D : FieldData) (hd : 2<D.q) (γ α : D.Lab) (j : Rank D) :
    fields D (unrank D γ α (.inr (.inr (.inl j))))=pData D.q (rankCount D) γ.val α.val j.val := by
  have hh := shift_pair α (j.val+1) (rank_bound D hd j).1
  simp only [unrank,rawUnrank,principal_fields,hh.1,hh.2,pData]

lemma cusp_fields (D : FieldData) (γ α : D.Lab) (j : Rank D) (k : D.Lab2) :
    fields D ((if h : D.IsCuspLabel k then some (.inl (.inr (.inr (.inr ⟨k,h⟩))) : Out D) else none).filter
      (fun o => decide (sourceFor D γ α o=some (.inr (.inr (.inr j)))))) =
    result (k.val%(D.q+1)≠0 ∧ k.val≤(D.q*k.val)%(D.q*D.q-1) ∧ k.val%(D.q-1)=γ.val ∧
      dist (rankCount D) (D.q+1) (k.val/(D.q-1)) (α.val+carry D.q α.val)=j.val) 3 k.val 0 := by
  have hC : D.IsCuspLabel k ↔ k.val%(D.q+1)≠0 ∧ k.val≤(D.q*k.val)%(D.q*D.q-1) := by
    simp only [FieldData.IsCuspLabel,Nat.dvd_iff_mod_eq_zero,frob_mod]
  have hR : D.restrLab k=γ ↔ k.val%(D.q-1)=γ.val := by
    rw [←(ZMod.val_injective (D.q-1)).eq_iff]; simp only [FieldData.restrLab,ZMod.val_natCast]
  let r := rankOf D (D.q+1) (k.val/(D.q-1)) (α.val+(slot D α).toNat)
  have hJ : r=j ↔ dist (rankCount D) (D.q+1) (k.val/(D.q-1)) (α.val+carry D.q α.val)=j.val :=
    Fin.ext_iff
  by_cases hc : D.IsCuspLabel k
  · have ⟨h1,h2⟩ := hC.mp hc
    by_cases hr : D.restrLab k=γ
    · have hc' := hR.mp hr
      by_cases hj : r=j
      · have hj' := hJ.mp hj
        simp only [r] at hj
        simp [hc,Option.filter,sourceFor,hr,hj,fields,FieldData.irrFields,result,h1,h2,hc',hj']
      · have hj' := mt hJ.mpr hj
        simp only [r] at hj
        simp [hc,Option.filter,sourceFor,hr,hj,fields,result,h1,h2,hc',hj']
    · have hr' := mt hR.mpr hr
      simp [hc,Option.filter,sourceFor,hr,fields,result,h1,h2,hr']
  · have hh := mt hC.mpr hc
    simp only [dif_neg hc,Option.filter_none,fields,result]
    rw [if_neg (fun e => hh ⟨e.1,e.2.1⟩)]

lemma c_spec (D : FieldData) (hd : 2<D.q) (γ α : D.Lab) (j : Rank D) :
    fields D (unrank D γ α (.inr (.inr (.inr j))))=cData D.q (rankCount D) γ.val α.val j.val := by
  let a := OfferOrbit.center D α
  let d : ZMod (D.q+1) := ((j.val+1:ℕ):ZMod (D.q+1))
  let u := liftFibre D γ (a+d)
  let v := liftFibre D γ (a-d)
  let k := if u.val≤v.val then u else v
  have hval : k.val=γ.val+(D.q-1)*min (a+d).val (a-d).val := by
    have hu := lift_val D γ (a+d); have hv := lift_val D γ (a-d)
    have hpos : 0<D.q-1 := by omega
    change (if u.val≤v.val then u else v).val=_
    have he : u.val≤v.val ↔ (a+d).val≤(a-d).val := by
      change (liftFibre D γ (a+d)).val≤(liftFibre D γ (a-d)).val ↔ _
      rw [hu,hv,Nat.add_le_add_iff_left,Nat.mul_le_mul_left_iff hpos]
    by_cases hh : u.val≤v.val
    · rw [if_pos hh,min_eq_left (he.mp hh)]; exact hu
    · rw [if_neg hh,min_eq_right (Nat.le_of_not_le (mt he.mpr hh))]; exact hv
  have hs := shift_pair a (j.val+1) (rank_bound D hd j).2
  have he := OfferOrbit.center_val D α
  change a.val=α.val+carry D.q α.val at he
  change (a+d).val=_ ∧ (a-d).val=_ at hs
  rw [hs.1,hs.2,he] at hval
  change fields D ((if h : D.IsCuspLabel k then some (.inl (.inr (.inr (.inr ⟨k,h⟩))) : Out D) else none).filter _) = _
  rw [cusp_fields,hval]; rfl

lemma forward_fields (D : FieldData) (hd : 2<D.q) (γ : D.Lab) (b : Bool) (u : Lane D) :
    fields D (forward D γ b u)=forModel D.q (rankCount D) γ.val b (word D u 0) (word D u 1)
      (u ⟨3*D.labW,by unfold laneWidth;omega⟩).toNat := by
  let a := candidate D γ b
  let t := word D u 0
  let x := word D u 1
  let c := u ⟨3*D.labW,by unfold laneWidth;omega⟩
  let j : Rank D := ⟨x%rankCount D,Nat.mod_lt _ (by unfold rankCount; positivity)⟩
  have ha : a.val=rootValue D.q γ.val b := root_val _ _ _
  have h1 : 2*a=γ ↔ (a.val+a.val)%(D.q-1)=γ.val := by
    rw [←(ZMod.val_injective (D.q-1)).eq_iff,doubled_val]
  have h2 : slot D a=b ↔ carry D.q a.val=b.toNat := by
    change slot D a=b ↔ (slot D a).toNat=b.toNat; cases slot D a <;> cases b <;> simp
  have h3 : c=false ↔ c.toNat=0 := by cases c <;> simp
  let good := 2*a=γ ∧ slot D a=b ∧ c=false
  have hg : good ↔ (a.val+a.val)%(D.q-1)=γ.val ∧ carry D.q a.val=b.toNat ∧ c.toNat=0 := by
    dsimp [good]; tauto
  change fields D (if good then unrank D γ a (channelOfWords D t x) else none)=forModel D.q (rankCount D) γ.val b t x c.toNat
  simp only [forModel,←ha,←hg]
  by_cases hr : good
  · rw [if_pos hr,if_pos hr]
    have hx : 2*a=γ := hr.1
    by_cases ht0 : t=0
    · simp [ht0,channelOfWords,unrank,rawUnrank,sourceFor,Option.filter,fields,FieldData.irrFields]
    by_cases ht1 : t=1
    · simp [ht1,channelOfWords,unrank,rawUnrank,sourceFor,Option.filter,hx,fields,FieldData.irrFields]
    by_cases ht4 : t=4
    · let v := a+(((D.q-1)/2:ℕ):D.Lab)
      have hv : v.val=(a.val+(D.q-1)/2)%(D.q-1) := by
        rw [show v=a+(((D.q-1)/2:ℕ):D.Lab) from rfl,ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]
      have hg' : 2*v=γ ↔ (v.val+v.val)%(D.q-1)=γ.val := by
        rw [←(ZMod.val_injective (D.q-1)).eq_iff,doubled_val]
      have hf : v≠a ↔ v.val≠a.val := (ZMod.val_injective (D.q-1)).ne_iff.symm
      norm_num [ht4,channelOfWords,unrank,rawUnrank]
      change fields D ((some (.inl (.inr (.inl v)) : Out D)).filter _) = _
      rw [←hv]
      by_cases hh : 2*v=γ <;> by_cases hne : v≠a <;>
        simp_all [sourceFor,Option.filter,fields,FieldData.irrFields,result]
    by_cases ht2 : t=2
    · norm_num [ht2,channelOfWords]; exact p_spec D hd γ a j
    · simp only [ht0,ht1,ht4,ht2,channelOfWords,if_false]; exact c_spec D hd γ a j
  · simp [hr,fields]

end ShuffleDecode
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open SortToolbox SortToolbox.Engine ShuffleKernel
namespace ShuffleWiring

def lane (w : ℕ) := 3*w+1
def logical (w : ℕ) := w+(w+2)^2
def source (f : Bool) (w : ℕ) := if f then w else w+lane w
def dest (f : Bool) (w : ℕ) := source (!f) w
def outSize (w : ℕ) := lane w+1
def quad (l : List Bool) := (List.replicate 10 l).flatten
def ticks (l : List Bool) := l++l++l++[false,false]

lemma quad_len (l : List Bool) : (quad l).length=10*l.length := by simp [quad];omega
lemma ticks_len (l : List Bool) : (ticks l).length=outSize l.length := by simp [ticks,outSize,lane];omega
lemma space (w : ℕ) : w+2*lane w+1≤logical w := by
  unfold logical lane; nlinarith [sq_nonneg ((w:ℤ)-1)]
lemma src_end (f : Bool) (w : ℕ) : source f w+lane w<logical w := by
  have hh := space w; cases f <;> simp [source] <;> omega

def paddedInput (cap : List Bool) (off len z : ℕ) : Wires :=
  (List.range cap.length).map fun i => if i<len then off+i else z

def input (f : Bool) (l : List Bool) : Table :=
  let w := l.length
  let cap := quad l
  let s := source f w
  let z := logical w
  [paddedInput cap 0 w z,paddedInput cap s w z,paddedInput cap (s+w) w z,
    paddedInput cap (s+3*w) 1 z]

def ops (f b : Bool) := if f then forwardOps b else backwardOps b
def indices (f : Bool) := if f then ShuffleKernel.forwardOutputs else ShuffleKernel.backwardOutputs
def model (f b : Bool) (q L g t x c : ℕ) := if f then forwardNat b q L g t x c else backwardNat b q L g t x c

def outAt (w z : ℕ) (v : Table) (i : ℕ) :=
  if i<3*w then ((v[i/w]?.getD [])[i%w]?).getD z
  else if i=3*w then z else ((v[3]?.getD [])[0]?).getD z

def bitsAt (w : ℕ) (v : List ℕ) (i : ℕ) :=
  if i<3*w then (v[i/w]?.getD 0).testBit (i%w)
  else if i=3*w then false else (v[3]?.getD 0).testBit 0

def outView (l : List Bool) (z : ℕ) (v : Table) : Wires :=
  (List.range (ticks l).length).map (outAt l.length z v)

def build (f b : Bool) (q L : ℕ) (l : List Bool) : Wires × BState :=
  let z := logical l.length
  let p := runProg q (quad l) z ((ops f b).map (lower L)) (input f l) (z+1,[])
  (outView l z (outputs (indices f) p.1 (zeros (quad l) z)),p.2)

lemma padded_ready (c : List Bool) (off len z : ℕ) (ho : off+len≤z) :
    Ready c.length (z+1) (paddedInput c off len z) := by
  refine ⟨by simp [paddedInput],?_⟩
  intro i hi; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi; split_ifs <;> omega

lemma in_ready (f : Bool) (l : List Bool) : Available (quad l).length (logical l.length+1) (input f l) := by
  have hh := src_end f l.length; have h0 := space l.length
  unfold lane at hh h0
  intro a ha; simp only [input,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> apply padded_ready <;> omega

lemma padded_value (c : List Bool) (off len z v : ℕ) (s : ℕ → Bool) (hcap : len≤c.length)
    (hv : v<2^len) (hzero : s z=false) (hin : ∀ i, i<len → s (off+i)=v.testBit i) :
    bitsVal s (paddedInput c off len z)=v := by
  apply bitsVal_eq_of_testBit
  · simp only [paddedInput,List.length_map,List.length_range]
    exact hv.trans_le (Nat.pow_le_pow_right (by decide) hcap)
  · intro k hk; simp only [paddedInput,List.getElem_map,List.getElem_range]
    by_cases he : k<len
    · simp [he,hin k he]
    · simp [he,hzero,Nat.testBit_lt_two_pow (hv.trans_le
        (Nat.pow_le_pow_right (by decide : 0<2) (show len≤k by omega)))]

lemma out_bound {w z M : ℕ} (hz : z<M) {v : Table} (hv : Available w M v) (j i : ℕ) :
    ((v[j]?.getD [])[i]?).getD z<M := by
  cases h : v[j]? with
  | none => simp [h,hz]
  | some a =>
    simp only [h,Option.getD_some]
    cases he : a[i]? with
    | none => simpa using hz
    | some k => exact (hv a (List.mem_of_getElem? h)).2 k (List.mem_of_getElem? he)

lemma out_value {C w z M : ℕ} (hw : 0<w) (hC : w≤C) (s : ℕ → Bool) (hz : s z=false)
    (v : Table) (hv : Available C M v) (hlen : v.length=4) (i : ℕ) :
    s (outAt w z v i)=bitsAt w (v.map (bitsVal s)) i := by
  have get (j k : ℕ) (hj : j<4) (hk : k<C) :
      s (((v[j]?.getD [])[k]?).getD z)=((v.map (bitsVal s))[j]?.getD 0).testBit k := by
    have hj' : j<v.length := by omega
    have hr := hv v[j] (List.getElem_mem hj')
    have hk' : k<(v[j]).length := by rw [hr.1];exact hk
    simp only [List.getElem?_eq_getElem hj',Option.getD_some,List.getElem?_map,Option.map_some,
      List.getElem?_eq_getElem hk']
    exact bitsVal_getElem_eq_testBit s v[j] k hk'
  unfold outAt bitsAt; split_ifs with h hh
  · exact get _ _ (Nat.div_lt_of_lt_mul (by omega)) (lt_of_lt_of_le (Nat.mod_lt _ hw) hC)
  · exact hz
  · exact get 3 0 (by decide) (by omega)

lemma out_length (l : List Bool) (z : ℕ) (v : Table) : (outView l z v).length=outSize l.length := by
  simp [outView,ticks_len]

lemma admits (f b : Bool) (q L w : ℕ) (hq : 2<q) (hR : q*q≤2^w) (hL : 0<L) (hLu : L≤q-2) :
    ∀ op ∈ (ops f b).map (lower L), op.Admissible q (10*w) := by
  have qlt : q<2^w := by nlinarith
  have hh : 2^w≤2^(10*w) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : q+1<2^w := by nlinarith
  have hn : 0<q*q-1 := Nat.sub_pos_of_lt (by nlinarith)
  intro op h
  let typeok (o : Op) : Bool := match o with
    | .fixed (.divmod _ _ (.num c)) => decide (c=2)
    | _ => true
  have memOK : (ops f b).all typeok=true := by
    cases f <;> cases b <;> rfl
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
  have hh' := List.all_eq_true.mp memOK o ho
  cases o with
  | rankMod j => change 0<L ∧ L<2^(10*w); omega
  | fixed s => cases s with
    | lit _ | add _ _ | sub _ _ | mul _ _ | cond _ _ _ _ => trivial
    | divmod flag j p =>
      cases p with
      | num c => change decide (c=2)=true at hh'; have he := of_decide_eq_true hh'; change 0<c ∧ c<2^(10*w); omega
      | order => change 0<q ∧ q<2^(10*w); omega
      | split => change 0<q-1 ∧ q-1<2^(10*w); omega
      | norm => change 0<q+1 ∧ q+1<2^(10*w); omega
      | squareMinusOne => change 0<q*q-1 ∧ q*q-1<2^(10*w); omega

end ShuffleWiring
end

set_option maxRecDepth 5000
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open SortToolbox SortToolbox.Engine ShuffleKernel
namespace ShuffleWiring

structure DataAt (f : Bool) (w g t x c : ℕ) (s : ℕ → Bool) : Prop where
  gamma : ∀ i, i<w → s i=g.testBit i
  tag : ∀ i, i<w → s (source f w+i)=t.testBit i
  param : ∀ i, i<w → s (source f w+w+i)=x.testBit i
  coin : s (source f w+3*w)=c.testBit 0

lemma data_values (f : Bool) (l : List Bool) (g t x c : ℕ) (s : ℕ → Bool) (hw : 0<l.length)
    (hg : g<2^l.length) (ht : t<2^l.length) (hx : x<2^l.length) (hc : c<2)
    (hs : DataAt f l.length g t x c s) (hz : s (logical l.length)=false) :
    (input f l).map (bitsVal s)=[g,t,x,c] := by
  let z := logical l.length
  have hW : l.length≤(quad l).length := by rw [quad_len];omega
  have h1 : 1≤(quad l).length := by omega
  simp only [input,List.map_cons,List.map_nil]
  congr 1
  · exact padded_value _ _ _ _ _ _ hW hg hz (by simpa using hs.gamma)
  congr 1
  · exact padded_value _ _ _ _ _ _ hW ht hz hs.tag
  congr 1
  · exact padded_value _ _ _ _ _ _ hW hx hz hs.param
  congr 1
  apply padded_value _ _ _ _ _ _ h1 (by simpa using hc) hz
  intro i hi; have he : i=0 := by omega
  simpa [he] using hs.coin

structure Spec (f b : Bool) (q L : ℕ) (l : List Bool) (p : Wires × BState) : Prop where
  fits : logical l.length+1≤p.2.1
  width : p.2.1≤logical l.length+1+122*allowance (10*l.length)
  size : p.2.2.length≤122*allowance (10*l.length)
  good : ∀ g∈p.2.2.reverse, g.Valid p.2.1 (logical l.length+1)
  out : ∀ i∈p.1, i<p.2.1
  len : p.1.length=outSize l.length
  value : ∀ (s : ℕ → Bool) (g t x c : ℕ), g<2^l.length → t<2^l.length → x<2^l.length → c<2 →
    (∀ i, logical l.length≤ i → s i=false) → DataAt f l.length g t x c s →
    ∀ i (hi : i<p.1.length), evalRaw p.2.2.reverse s p.1[i] =
      bitsAt l.length (model f b q L g t x c) i

lemma spec (f b : Bool) (q L : ℕ) (l : List Bool) (hq : 2<q) (hR : q*q≤2^l.length)
    (hL : 0<L) (hLu : L≤q-2) : Spec f b q L l (build f b q L l) := by
  let z := logical l.length
  let cap := quad l
  let p := runProg q cap z ((ops f b).map (lower L)) (input f l) (z+1,[])
  let o := outputs (indices f) p.1 (zeros cap z)
  have hcap : cap.length=10*l.length := quad_len l
  have had : ∀ op∈(ops f b).map (lower L), op.Admissible q cap.length := by
    rw [hcap]; exact admits f b q L l.length hq hR hL hLu
  have hN : ((ops f b).map (lower L)).length≤122 := by
    rw [List.length_map]; cases f <;> cases b <;> decide
  have hC : (indices f).length=4 := by cases f <;> rfl
  obtain ⟨hready,hwidth,hsize,hInv⟩ := prog_spec ((ops f b).map (lower L)) q cap (st := (z+1,[])) (t := input f l)
    (Nat.lt_succ_self z) (in_ready f l) had
  change Available cap.length p.2.1 p.1 at hready
  change p.2.1≤z+1+_ at hwidth
  change p.2.2.length≤0+_ at hsize
  obtain ⟨hle,gs,he,hgood,hact⟩ := hInv
  change z+1≤p.2.1 at hle
  have hz' : z<p.2.1 := by omega
  have hgs : p.2.2.reverse=gs := by change p.2.2=gs.reverse++[] at he; simp [he]
  have hr : Available cap.length p.2.1 o := by
    intro a ha; obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha; exact avail_lookup hz' hready j
  have hlen : o.length=4 := by simp [o,outputs,hC]
  have htotal := Nat.mul_le_mul_right (allowance cap.length) hN
  change Spec f b q L l (outView l z o,p.2)
  refine ⟨hle,?_,?_,?_,?_,out_length l z o,?_⟩
  · change p.2.1≤z+1+_;rw [←hcap]; omega
  · change p.2.2.length≤_;rw [←hcap];omega
  · simpa only [hgs] using hgood
  · intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    unfold outAt; split_ifs <;> first | exact out_bound hz' hr _ _ | exact hz'
  · intro s g t x c hg ht hx hc hz data i hi
    have hw : 0<l.length := by
      by_contra h; rw [show l.length=0 by omega,pow_zero] at hR; nlinarith
    have hzero : s z=false := hz z le_rfl
    obtain ⟨hlo,_,hv⟩ := hact s (fun j hj => hz j (by change z+1≤j at hj;omega))
    have htable := data_values f l g t x c s hw hg ht hx hc data hzero
    have hvals : p.1.map (bitsVal (evalRaw gs s)) =
        valProg q cap.length ((ops f b).map (lower L)) [g,t,x,c] := by
      simpa only [htable] using hv hzero
    have hnew : evalRaw gs s z=false := (hlo z (Nat.lt_succ_self _)).trans hzero
    have ho : o.map (bitsVal (evalRaw gs s))=
        outputs (indices f) (p.1.map (bitsVal (evalRaw gs s))) 0 := by
      unfold o outputs; rw [List.map_map]
      exact List.map_congr_left fun j _ => (word_lookup cap _ hnew p.1 j).symm
    have ho' : o.map (bitsVal (evalRaw gs s))=model f b q L g t x c := by
      rw [ho,hvals,hcap]
      have hcc : c<2^l.length := hc.trans_le (Nat.one_lt_two_pow hw.ne')
      cases f
      · exact backward_eval b q L l.length g t x c hq hR hL hLu hg ht hx hcc
      · exact forward_eval b q L l.length g t x c hq hR hL hLu hg ht hx hcc
    change evalRaw p.2.2.reverse s (outView l z o)[i]=_
    rw [hgs]
    simp only [outView,List.getElem_map,List.getElem_range]
    rw [out_value hw (by rw [hcap];omega) _ hnew o hr hlen i,ho']

end ShuffleWiring
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open SortToolbox SortToolbox.Engine
namespace ShuffleWiring

def targetAt (f : Bool) (w i : ℕ) := if i<lane w then dest f w+i else logical w-1
def targets (f : Bool) (l : List Bool) := (List.range (ticks l).length).map (targetAt f l.length)
def temp (l : List Bool) (M : ℕ) := (List.range (ticks l).length).map (M+·)

lemma target_len (f : Bool) (l : List Bool) : (targets f l).length=outSize l.length := by simp [targets,ticks_len]
lemma temp_len (l : List Bool) (M : ℕ) : (temp l M).length=outSize l.length := by simp [temp,ticks_len]
lemma target_get (f : Bool) (l : List Bool) (i : ℕ) (hi : i<(targets f l).length) :
    (targets f l)[i]=targetAt f l.length i := by simp [targets]
lemma temp_get (l : List Bool) (M i : ℕ) (hi : i<(temp l M).length) :
    (temp l M)[i]=M+i := by simp [temp]
lemma target_lt (f : Bool) (l : List Bool) (i : ℕ) (hi : i∈targets f l) : i<logical l.length := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  have H := src_end (!f) l.length
  unfold targetAt dest;split_ifs <;> omega
lemma target_ne_src (f : Bool) (l : List Bool) (i : ℕ) (hi : i∈targets f l) :
    ¬i<l.length ∧ ¬(source f l.length≤ i ∧ i<source f l.length+lane l.length) := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  let w := l.length;have H := space w
  cases f <;> simp only [targetAt,dest,source,Bool.not_false,Bool.not_true,if_true,if_false,Bool.false_eq_true] <;>
    split_ifs <;> change _ ∧ _ <;> dsimp [w] at H <;> omega
lemma temp_range (l : List Bool) (M i : ℕ) (hi : i∈temp l M) :
    M≤ i ∧ i<M+outSize l.length := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  have hh : k<outSize l.length := by simpa [ticks_len] using hk
  omega
lemma temp_nodup (l : List Bool) (M : ℕ) : (temp l M).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro a b he; exact Nat.add_left_cancel he
lemma targ_nodup (f : Bool) (l : List Bool) : (targets f l).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j e
  have hi := lt_of_lt_of_eq i.isLt (target_len f l); have hj := lt_of_lt_of_eq j.isLt (target_len f l)
  change (targets f l)[i.val]=(targets f l)[j.val] at e
  rw [target_get,target_get] at e
  have H := src_end (!f) l.length
  apply Fin.ext
  unfold targetAt dest at e; unfold outSize at hi hj
  split_ifs at e <;> omega

def targetStage (gs : List RGate) (out xs ys : List ℕ) : List RGate :=
  swapPairsRaw xs ys ++ (gs ++ List.zipWith rgCnot out ys ++ gs.reverse) ++ swapPairsRaw xs ys

lemma stage_action {S M : ℕ} (hSM : S≤M) {gs : List RGate} (hgs : ∀ g∈gs, g.Valid M S)
    {out xs ys : List ℕ} (ho : out.length=ys.length) (hx : xs.length=ys.length)
    (hnx : xs.Nodup) (hny : ys.Nodup) (hxl : ∀ i∈xs, i<M) (hyl : ∀ i∈ys,M ≤ i) (hol : ∀ i∈out,i<M)
    (s : ℕ → Bool) :
    let sw := evalRaw (swapPairsRaw xs ys) s
    let fin := evalRaw (targetStage gs out xs ys) s
    (∀ k (hk : k<xs.length), fin xs[k] = xor (s xs[k]) (evalRaw gs sw (out[k]'(by omega)))) ∧
    (∀ i, i∉xs → fin i=s i) := by
  let sw := evalRaw (swapPairsRaw xs ys) s
  let ms := gs++List.zipWith rgCnot out ys++gs.reverse
  let mid := evalRaw ms sw
  have dis : ∀ x∈xs,∀ y∈ys,x≠y := fun x h y k => ne_of_lt ((hxl x h).trans_le (hyl y k))
  have pre := evalRaw_swapPairsRaw hx hnx hny dis s
  have post := evalRaw_swapPairsRaw hx hnx hny dis mid
  have middle := evalRaw_stage_xor_uncompute hSM hgs ho hny hol hyl sw
  have eqfin : evalRaw (targetStage gs out xs ys) s=evalRaw (swapPairsRaw xs ys) mid := by
    simp only [targetStage,evalRaw_append,mid,ms,sw]
  dsimp only
  rw [eqfin]
  constructor
  · intro k hk; have hy : k<ys.length := by omega
    rw [(post.1 k hk).1]
    change evalRaw ms sw ys[k]=_
    rw [(middle.2.1 k hy)]
    change xor (evalRaw (swapPairsRaw xs ys) s ys[k]) _=_
    rw [(pre.1 k hk).2]
  · intro i hi
    by_cases hiy : i∈ys
    · obtain ⟨k,hk,e⟩ := List.getElem_of_mem hiy
      have hk' : k<xs.length := by omega
      rw [←e,(post.1 k hk').2]
      change evalRaw ms sw xs[k]=_
      rw [middle.1 _ (hxl _ (List.getElem_mem hk'))]; exact (pre.1 k hk').1
    · rw [post.2 i hi hiy]
      have he : mid i=sw i := by
        by_cases hm : i<M
        · exact middle.1 i hm
        · exact middle.2.2 i (by omega) hiy
      exact he.trans (pre.2 i hi hiy)

end ShuffleWiring
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open SortToolbox SortToolbox.Engine ShuffleKernel
namespace ShuffleWiring

def stage (f : Bool) (l : List Bool) (M : ℕ) (p : Wires × BState) :=
  targetStage p.2.2.reverse p.1 (targets f l) (temp l M)
lemma oracle (f b : Bool) (q L : ℕ) (l : List Bool) {p : Wires × BState} (hp : Spec f b q L l p)
    {M : ℕ} (hM : p.2.1≤ M) (s : ℕ → Bool) (g t x c : ℕ) (hg : g<2^l.length) (ht : t<2^l.length)
    (hx : x<2^l.length) (hc : c<2) (data : DataAt f l.length g t x c s)
    (hz : ∀ i,logical l.length ≤ i → s i=false) :
    (∀ j (hj : j< outSize l.length),
      evalRaw (stage f l M p) s (targetAt f l.length j)=
        xor (s (targetAt f l.length j)) (bitsAt l.length (model f b q L g t x c) j)) ∧
    (∀ i, i∉targets f l → evalRaw (stage f l M p) s i=s i) := by
  let w := l.length
  let N := logical w
  let xs := targets f l
  let ys := temp l M
  let gs := p.2.2.reverse
  let sw := evalRaw (swapPairsRaw xs ys) s
  let u := fun i => if i< M then sw i else false
  have hNM : N< M := lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self N) hp.fits) hM
  have hlx : xs.length=outSize w := target_len f l
  have hly : ys.length=outSize w := temp_len l M
  have hm : xs.length=ys.length := hlx.trans hly.symm
  have ho : p.1.length=ys.length := hp.len.trans hly.symm
  have hxl (i : ℕ) (hi : i∈xs) : i< M := (target_lt f l _ hi).trans hNM
  have hyl (i : ℕ) (hi : i∈ys) : M ≤ i := (temp_range l M _ hi).1
  have hgs (a : RGate) (ha : a∈gs) := RGate.Valid_mono (hp.good a ha) hM (le_refl _)
  have hol (i : ℕ) (hi : i∈p.1) : i< M := (hp.out i hi).trans_le hM
  have nxs := targ_nodup f l
  have nys := temp_nodup l M
  have dis : ∀ i∈xs,∀ j∈ys,i≠j := fun i hi j hj => ne_of_lt ((hxl i hi).trans_le (hyl j hj))
  have pre := evalRaw_swapPairsRaw hm nxs nys dis s
  have H := stage_action (Nat.le_of_lt_succ (Nat.succ_lt_succ hNM)) hgs ho hm nxs nys hxl hyl hol s
  have safe (i : ℕ) (hi : i< M) (hd : i∉xs) : u i=s i := by
    have ht : i∉ys := fun he => Nat.not_le_of_lt hi (hyl i he)
    simp only [u,if_pos hi,sw]; exact pre.2 i hd ht
  have u0 : ∀ i,N ≤ i → u i=false := by
    intro i hi; by_cases hm : i< M
    · have he : i∉xs := fun he => (Nat.not_lt_of_le hi) (target_lt f l _ he)
      rw [safe i hm he,hz i hi]
    · simp [u,hm]
  have hs0 (i : ℕ) (hi : i< w) : u i=s i := by
    have hw := space w
    apply safe i (by omega)
    exact fun he => (target_ne_src f l _ he).1 hi
  have hs1 (i : ℕ) (hi : i< lane w) : u (source f w+i)=s (source f w+i) := by
    have hsrc := src_end f w
    apply safe _ (by omega)
    intro he; apply (target_ne_src f l _ he).2
    change source f w≤ source f w+i ∧ source f w+i< source f w+lane w; omega
  have ud : DataAt f w g t x c u := by
    refine ⟨fun i hi => (hs0 i hi).trans (data.gamma i hi),fun i hi => (hs1 i (by unfold lane;omega)).trans (data.tag i hi),?_,?_⟩
    · intro i hi
      rw [Nat.add_assoc,hs1 (w+i) (by unfold lane;omega),←Nat.add_assoc]
      exact data.param i hi
    · rw [hs1 (3*w) (by unfold lane;omega)]; exact data.coin
  have ueq : ∀ i, i< M → sw i=u i := fun i hi => by simp [u,hi]
  have evaluation := evalRaw_congr_lt gs (fun a ha => RGate.Valid_mono (hgs a ha) le_rfl (Nat.zero_le _)) sw u ueq
  refine ⟨?_,H.2⟩
  intro j hj
  have hj' : j< xs.length := by rw [hlx]; exact hj
  have hj'' : j< p.1.length := by rw [hp.len];exact hj
  have he := H.1 j hj'
  change evalRaw (stage f l M p) s (targets f l)[j] =
    xor (s ((targets f l)[j])) (evalRaw gs sw p.1[j]) at he
  rw [target_get,evaluation _ (hol _ (List.getElem_mem hj'')),hp.value u g t x c hg ht hx hc u0 ud j hj''] at he
  exact he

end ShuffleWiring
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers SortToolbox.Engine ShuffleKernel ShuffleMeaning
namespace ShuffleWiring

def loaded (D : FieldData) (γ : D.Lab) (v : Lanes D) (i : ℕ) : Bool :=
  let w := D.labW
  let A := lane w
  let N := logical w
  if h : i< w then γ.val.testBit i
  else if h : i< w+A then v.1 ⟨i-w,by change _< A; omega⟩
  else if h : i< w+2*A then v.2.1 ⟨i-(w+A),by change _< A;omega⟩
  else if h : i< N-1 then v.2.2.1 ⟨i-(w+2*A),by
    change _<(w+2)^2-(2*A+1); dsimp [N,logical] at h; omega⟩
  else if i=N-1 then v.2.2.2 else false

def readLane {D : FieldData} (f : Bool) (v : Lanes D) : Lane D := if f then v.1 else v.2.1
def toggle {D : FieldData} (f : Bool) (v : Lanes D) (a : Lane D) (t : Bool) : Lanes D :=
  if f then (v.1,laneXor v.2.1 a,v.2.2.1,v.2.2.2 ^^ t)
  else (laneXor v.1 a,v.2.1,v.2.2.1,v.2.2.2 ^^ t)

lemma at_gamma (D : FieldData) (γ : D.Lab) (v : Lanes D) (i : ℕ) (hi : i< D.labW) :
    loaded D γ v i=γ.val.testBit i := by simp [loaded,hi]
lemma at_A (D : FieldData) (γ : D.Lab) (v : Lanes D) (i : Fin (laneWidth D)) :
    loaded D γ v (D.labW+i.val)=v.1 i := by
  have hi : i.val< lane D.labW := i.isLt
  simp [loaded,hi]
lemma at_B (D : FieldData) (γ : D.Lab) (v : Lanes D) (i : Fin (laneWidth D)) :
    loaded D γ v (D.labW+lane D.labW+i.val)=v.2.1 i := by
  have hi : i.val< lane D.labW := i.isLt
  simp [loaded,show ¬D.labW+lane D.labW+i.val< D.labW by omega,
    show D.labW+lane D.labW+i.val< D.labW+2*lane D.labW by omega]
lemma at_flag (D : FieldData) (γ : D.Lab) (v : Lanes D) :
    loaded D γ v (logical D.labW-1)=v.2.2.2 := by
  have H := space D.labW
  simp [loaded,show ¬logical D.labW-1< D.labW by omega,
    show ¬logical D.labW-1< D.labW+lane D.labW by omega,
    show ¬logical D.labW-1< D.labW+2*lane D.labW by omega]
lemma at_high (D : FieldData) (γ : D.Lab) (v : Lanes D) (i : ℕ) (hi : logical D.labW ≤ i) :
    loaded D γ v i=false := by
  have H := space D.labW
  simp [loaded,show ¬i< D.labW by omega,show ¬i< D.labW+lane D.labW by omega,
    show ¬i< D.labW+2*lane D.labW by omega,show ¬i< logical D.labW-1 by omega,
    show i≠logical D.labW-1 by omega]
lemma at_source (D : FieldData) (γ : D.Lab) (v : Lanes D) (f : Bool) (i : Fin (laneWidth D)) :
    loaded D γ v (source f D.labW+i.val)=readLane f v i := by
  cases f; exact at_B D γ v i; exact at_A D γ v i

lemma at_toggled (D : FieldData) (γ : D.Lab) (v : Lanes D) (f : Bool) (a : Lane D) (t : Bool)
    (j : ℕ) (hj : j< outSize D.labW) :
    loaded D γ (toggle f v a t) (targetAt f D.labW j) =
      xor (loaded D γ v (targetAt f D.labW j)) (if h : j< laneWidth D then a ⟨j,h⟩ else t) := by
  have hh : j< laneWidth D ↔ j< lane D.labW := Iff.rfl
  by_cases h : j< laneWidth D
  · have jj : (⟨j,h⟩ : Fin (laneWidth D)).val=j := rfl
    simp only [targetAt,if_pos (hh.mp h),dif_pos h]
    cases f
    · exact (at_A D γ _ ⟨j,h⟩).trans (congrArg (fun x => xor x (a ⟨j,h⟩)) (at_A D γ v ⟨j,h⟩).symm)
    · exact (at_B D γ _ ⟨j,h⟩).trans (congrArg (fun x => xor x (a ⟨j,h⟩)) (at_B D γ v ⟨j,h⟩).symm)
  · simp only [targetAt,if_neg (mt hh.mpr h),dif_neg h,at_flag];cases f <;> rfl

lemma unchanged (D : FieldData) (γ : D.Lab) (v : Lanes D) (f : Bool) (a : Lane D) (t : Bool)
    (l : List Bool) (hl : l.length=D.labW) (i : ℕ) (hi : i∉targets f l) :
    loaded D γ (toggle f v a t) i=loaded D γ v i := by
  let w := D.labW
  have H := space w
  have miss (j : ℕ) (hj : j< outSize w) : i≠targetAt f w j := by
    intro he; apply hi
    apply List.mem_map.mpr; refine ⟨j,?_,?_⟩
    · simpa [ticks_len,hl,w] using hj
    · simpa only [hl] using he.symm
  have hflag : i≠logical w-1 := by simpa [targetAt] using miss (lane w) (by unfold outSize;omega)
  have hdst : ¬(dest f w≤ i ∧ i< dest f w+lane w) := by
    intro h; have hk : i-dest f w< lane w := by omega
    have he := miss (i-dest f w) (by unfold outSize;omega)
    simp [targetAt,hk] at he; omega
  cases f <;> simp only [dest,source,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] at hdst
  all_goals simp only [loaded,toggle,Bool.false_eq_true,if_true,if_false] 
  all_goals split_ifs <;> first | rfl | (change D.labW=w at *; omega) | (dsimp [w] at *; omega)

lemma word_bit (D : FieldData) (a : Lane D) (k j : ℕ) (h : k*D.labW+j< laneWidth D) (hj : j< D.labW) :
    (word D a k).testBit j=a ⟨k*D.labW+j,h⟩ := by
  unfold word; rw [ShuffleFacts.read_eq]
  rw [←bitsVal_getElem_eq_testBit _ _ j (by simpa using hj)]
  simp [h]

lemma word_bound (D : FieldData) (a : Lane D) (k : ℕ) : word D a k<2^D.labW := by
  unfold word; rw [ShuffleFacts.read_eq]; simpa using bitsVal_lt _ ((List.range D.labW).map (k*D.labW+·))

lemma given (D : FieldData) (γ : D.Lab) (v : Lanes D) (f : Bool) :
    let a := readLane f v
    DataAt f D.labW γ.val (word D a 0) (word D a 1) (a ⟨3*D.labW,by unfold laneWidth;omega⟩).toNat
      (loaded D γ v) := by
  dsimp only
  refine ⟨at_gamma D γ v,?_,?_,?_⟩
  · intro i hi
    have he := word_bit D (readLane f v) 0 i (by unfold laneWidth;omega) hi
    simp only [zero_mul,zero_add] at he
    exact (at_source D γ v f ⟨i,by unfold laneWidth;omega⟩).trans he.symm
  · intro i hi
    have he := word_bit D (readLane f v) 1 i (by unfold laneWidth;omega) hi
    simp only [one_mul] at he
    rw [Nat.add_assoc]
    exact (at_source D γ v f ⟨D.labW+i,by unfold laneWidth;omega⟩).trans he.symm
  · rw [show loaded D γ v (source f D.labW+3*D.labW)=_ from at_source D γ v f ⟨3*D.labW,by unfold laneWidth;omega⟩]
    cases (readLane f v ⟨3*D.labW,by unfold laneWidth;omega⟩) <;> rfl

end ShuffleWiring
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers SortToolbox.Engine ShuffleKernel ShuffleMeaning
namespace ShuffleWiring

lemma copy_false (D : FieldData) (γ : D.Lab) (μ : D.Irr) :
    (splitLanes D (physical D 0 γ (.inl μ))).1 ⟨3*D.labW,by unfold laneWidth;omega⟩=false := by
  have hi : (Fin.natAdd D.labW (⟨3*D.labW,by have := lanes_fit D;unfold laneWidth at *;omega⟩ :
    Fin (suffixWidth D 0))).val<4*D.labW+1 := by rw [Fin.val_natAdd];simp;omega
  simp only [splitLanes,physical,padTo,dif_pos hi,gammaExtCode]
  change Fin.append _ (fun _ : Fin 1 => false) (⟨D.labW+3*D.labW,by omega⟩ : Fin (4*D.labW+1))=false
  rw [show (⟨D.labW+3*D.labW,by omega⟩:Fin (4*D.labW+1))=Fin.natAdd (4*D.labW) (0:Fin 1) by apply Fin.ext;simp;omega,
    Fin.append_right]

lemma fields_bit (D : FieldData) (hd : 2< D.q) (γ : D.Lab) (μ : D.Irr) (i : Fin (laneWidth D)) :
    bitsAt D.labW (fields D (some (.inl μ))) i.val=(splitLanes D (physical D 0 γ (.inl μ))).1 i := by
  let w := D.labW
  have hw : 0< w := by have := ParityCircuit.four_le_labW D hd;dsimp [w];omega
  have hi : i.val<3*w+1 := i.isLt
  by_cases hm : i.val<3*w
  · let j : Fin 3 := ⟨i.val/w,Nat.div_lt_of_lt_mul (by omega)⟩
    let k := i.val%w
    have hk : k< w := Nat.mod_lt _ hw
    have e : j.val*w+k=i.val := by change i.val/w*w+i.val%w=i.val;rw [Nat.mul_comm,Nat.div_add_mod]
    have hl : j.val*D.labW+k< laneWidth D := e ▸ i.isLt
    have hbit := word_bit D (splitLanes D (physical D 0 γ (.inl μ))).1 j.val k hl hk
    rw [ShuffleFacts.physical_word D hd γ μ j] at hbit
    have hs (j : Fin 3) : ([D.irrFields μ 0,D.irrFields μ 1,D.irrFields μ 2,1][j.val]?.getD 0)=D.irrFields μ j := by
      fin_cases j <;> rfl
    change i.val<3*D.labW at hm
    simp only [bitsAt,fields,if_pos hm]
    change ([D.irrFields μ 0,D.irrFields μ 1,D.irrFields μ 2,1][j.val]?.getD 0).testBit k=_
    rw [hs j,hbit]; exact congrArg _ (Fin.ext e)
  · have he : i.val=3*D.labW := by dsimp [w] at hi hm;omega
    have hI : i=(⟨3*D.labW,by unfold laneWidth;omega⟩ : Fin (laneWidth D)) := Fin.ext he
    simp only [hI,Fin.val_mk,bitsAt,lt_self_iff_false,if_false,if_true,copy_false]

lemma seed_bit (D : FieldData) (hd : 2< D.q) (j : Channel D) (i : Fin (laneWidth D)) :
    bitsAt D.labW [tag D j,idx D j,0,0] i.val=(splitLanes D (seed D j false)).1 i := by
  let w := D.labW
  have hw : 0< w := by have := ParityCircuit.four_le_labW D hd;dsimp [w];omega
  have H := lanes_fit D
  have hi : i.val< laneWidth D := i.isLt
  have hne : (⟨i.val,by omega⟩:Fin (suffixWidth D 0))≠rejectionWire D 0 := by
    intro e; have he := congrArg Fin.val e; change i.val=suffixWidth D 0-1 at he;omega
  simp only [splitLanes,seed,if_neg hne,bitsAt]
  by_cases h0 : i.val< D.labW
  · simp [h0,show i.val<3*D.labW by omega,show i.val≠3*D.labW by omega,
      Nat.div_eq_of_lt h0,Nat.mod_eq_of_lt h0]
  by_cases h1 : i.val<2*D.labW
  · have e : i.val=D.labW+(i.val-D.labW) := by omega
    have hk : i.val-D.labW< D.labW := by omega
    have hq : i.val/D.labW=1 := by
      have ho : 1 ≤ i.val/D.labW := (Nat.le_div_iff_mul_le hw).mpr (by omega)
      have up : i.val/D.labW<2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hm : i.val%D.labW=i.val-D.labW := by
      have H := congrArg (fun n => n%D.labW) e; simpa [Nat.add_mod_left,Nat.mod_eq_of_lt hk] using H
    simp [h0,h1,show i.val<3*D.labW by omega,show i.val≠3*D.labW by omega,hq,hm]
  by_cases h2 : i.val<3*D.labW
  · have hq : i.val/D.labW=2 := by
      have he := Nat.div_add_mod i.val D.labW
      have lo := Nat.le_div_iff_mul_le hw |>.mpr (show 2*w≤ i.val by dsimp [w];omega)
      have up : i.val/w<3 := Nat.div_lt_of_lt_mul (by dsimp [w];omega)
      change i.val/w=2;omega
    simp [h0,h1,h2,show i.val≠3*D.labW by omega,hq]
  · simp [h0,h1,h2]

def delta (D : FieldData) (γ : D.Lab) (b f : Bool) (a : Lane D) : Lane D :=
  if f then (forward D γ b a).elim (fun _ => false) (fun o => (splitLanes D (physical D 0 γ o)).1)
  else (splitLanes D (seed D (backward D γ b a) false)).1
def deltaFlag (D : FieldData) (γ : D.Lab) (b f : Bool) (a : Lane D) :=
  if f then (forward D γ b a).isSome else false

lemma no_copy (D : FieldData) (hd : 2< D.q) (γ : D.Lab) (b : Bool) (a : Lane D) (μ : D.Irr) :
    forward D γ b a ≠ some (.inr μ) := by
  intro he
  simp only [forward] at he; split_ifs at he with h
  · have hh := (OfferUnrank.inverse D hd γ _ h.1 _ _).mp he
    simp [sourceFor] at hh

lemma delta_bits (D : FieldData) (hd : 2< D.q) (γ : D.Lab) (b f : Bool) (a : Lane D) (i : ℕ)
    (hi : i< outSize D.labW) :
    bitsAt D.labW (model f b D.q (rankCount D) γ.val (word D a 0) (word D a 1)
      (a ⟨3*D.labW,by unfold laneWidth;omega⟩).toNat) i=
        if h : i< laneWidth D then delta D γ b f a ⟨i,h⟩ else deltaFlag D γ b f a := by
  cases f
  · simp only [model,Bool.false_eq_true,if_false,backward_model,ShuffleMeaning.backModel_spec,delta,deltaFlag]
    split_ifs with h
    · exact seed_bit D hd (backward D γ b a) ⟨i,h⟩
    · have he : i=3*D.labW+1 := by unfold outSize lane at hi;unfold laneWidth at h;omega
      simp [bitsAt,he,show ¬3*D.labW+1<3*D.labW by omega]
  · simp only [model,if_true,forward_model,←ShuffleDecode.forward_fields D hd γ b a,delta,deltaFlag]
    cases he : forward D γ b a with
    | none =>
      simp [fields,bitsAt]; intro h
      have hh : i/D.labW<3 := Nat.div_lt_of_lt_mul (by omega)
      interval_cases k : i/D.labW <;> simp
    | some o =>
      rcases o with μ|μ
      · split_ifs with ht
        · exact fields_bit D hd γ μ ⟨i,ht⟩
        · have hI : i=3*D.labW+1 := by unfold outSize lane at hi;unfold laneWidth at ht;omega
          simp [bitsAt,fields,hI,show ¬3*D.labW+1<3*D.labW by omega,Nat.testBit_zero]
      · exact (no_copy D hd γ b a μ he).elim

end ShuffleWiring
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers SortToolbox.Engine ShuffleKernel ShuffleMeaning
namespace ShuffleWiring

def top (b : Bool) (q L : ℕ) (l : List Bool) := max (build true b q L l).2.1 (build false b q L l).2.1
def width (b : Bool) (q L : ℕ) (l : List Bool) := top b q L l + outSize l.length
def wires (f : Bool) (l : List Bool) := (List.range (ticks l).tail.length).map (source f l.length+·)
def net (b : Bool) (q L : ℕ) (l : List Bool) :=
  let M := top b q L l
  stage true l M (build true b q L l) ++ stage false l M (build false b q L l) ++
    swapPairsRaw (wires true l) (wires false l)
def circuit (b : Bool) (q L : ℕ) (l : List Bool) := compileRaw (width b q L l) (net b q L l)

lemma stage_loaded (D : FieldData) (hd : 2< D.q) (γ : D.Lab) (b f : Bool) (l : List Bool)
    (hl : l.length=D.labW) (v : Lanes D) :
    evalRaw (stage f l (top b D.q (rankCount D) l) (build f b D.q (rankCount D) l)) (loaded D γ v)=
      loaded D γ (toggle f v (delta D γ b f (readLane f v)) (deltaFlag D γ b f (readLane f v))) := by
  let a := readLane f v
  have hR : D.q*D.q≤2^l.length := by simpa [hl,pow_two] using ParityCircuit.q_sq_le_two_pow_labW D
  have hL := OfferBounds.count_bounds D hd
  have hp := spec f b D.q (rankCount D) l hd hR hL.1 hL.2.1
  have hM : (build f b D.q (rankCount D) l).2.1≤ top b D.q (rankCount D) l := by
    cases f; exact Nat.le_max_right _ _; exact Nat.le_max_left _ _
  have hg : γ.val<2^l.length := by have h := ZMod.val_lt γ; change γ.val< D.q-1 at h; have hk : D.q≤ D.q*D.q := Nat.le_mul_self _; omega
  have ht : word D a 0<2^l.length := by rw [hl]; exact word_bound D a 0
  have hx : word D a 1<2^l.length := by rw [hl]; exact word_bound D a 1
  let c := a ⟨3*D.labW,by unfold laneWidth;omega⟩
  have H := oracle f b D.q (rankCount D) l hp hM (loaded D γ v) γ.val (word D a 0) (word D a 1) c.toNat
    hg ht hx (by cases c <;> decide) (by rw [hl];exact given D γ v f) (by rw [hl];exact at_high D γ v)
  funext i
  by_cases hi : i∈targets f l
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have hk : j< outSize l.length := by simpa [ticks_len] using hj
    have he := H.1 j hk
    rw [hl] at he hk ⊢
    rw [he,at_toggled]
    · exact congrArg _ (delta_bits D hd γ b f a j hk)
    · exact hk
  · exact (H.2 i hi).trans (unchanged D γ v f _ _ l hl i hi).symm

lemma wires_len (f : Bool) (l : List Bool) : (wires f l).length=lane l.length := by
  simp [wires,ticks_len,outSize]
lemma wires_all (f : Bool) (l : List Bool) (i : ℕ) : i∈wires f l ↔ source f l.length≤ i ∧ i< source f l.length+lane l.length := by
  simp only [wires,List.mem_map,List.mem_range,List.length_tail,ticks_len,outSize,Nat.add_sub_cancel]
  constructor
  · rintro ⟨j,hj,rfl⟩; omega
  · rintro ⟨h1,h2⟩; exact ⟨i-source f l.length,by omega,by omega⟩
lemma wires_nodup (f : Bool) (l : List Bool) : (wires f l).Nodup :=
  List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) List.nodup_range
lemma disjoint_wires (l : List Bool) : ∀ i∈wires true l,∀ j∈wires false l,i≠j := by
  intro i hi j hj
  have hx := (wires_all _ _ _).mp hi;have hy := (wires_all _ _ _).mp hj
  simp only [source,if_true,Bool.false_eq_true,if_false] at hx hy;omega

def exchanged {D : FieldData} (v : Lanes D) : Lanes D := (v.2.1,v.1,v.2.2)
lemma swap_loaded (D : FieldData) (γ : D.Lab) (v : Lanes D) (l : List Bool) (hl : l.length=D.labW) :
    evalRaw (swapPairsRaw (wires true l) (wires false l)) (loaded D γ v)=loaded D γ (exchanged v) := by
  have H := evalRaw_swapPairsRaw ((wires_len true l).trans (wires_len false l).symm)
    (wires_nodup true l) (wires_nodup false l) (disjoint_wires l) (loaded D γ v)
  funext i
  by_cases ha : i∈wires true l
  · obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ha
    have hk : j< laneWidth D := by rwa [wires_len,hl] at hj
    have e := (H.1 j hj).1
    simp only [wires,List.getElem_map,List.getElem_range,hl] at e ⊢
    exact e.trans ((at_B D γ v ⟨j,hk⟩).trans (at_A D γ (exchanged v) ⟨j,hk⟩).symm)
  by_cases hb : i∈wires false l
  · obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hb
    have hk : j< laneWidth D := by rwa [wires_len,hl] at hj
    have hj' : j<(wires true l).length := by rw [wires_len,hl];exact hk
    have e := (H.1 j hj').2
    simp only [wires,List.getElem_map,List.getElem_range,hl] at e ⊢
    exact e.trans ((at_A D γ v ⟨j,hk⟩).trans (at_B D γ (exchanged v) ⟨j,hk⟩).symm)
  rw [H.2 i ha hb]
  simp only [wires_all,hl,source,if_true,Bool.false_eq_true,if_false] at ha hb
  simp only [loaded,exchanged]; split_ifs <;> first | rfl | omega

lemma net_loaded (D : FieldData) (hd : 2< D.q) (γ : D.Lab) (b : Bool) (l : List Bool)
    (hl : l.length=D.labW) (z : Suffix D 0) :
    evalRaw (net b D.q (rankCount D) l) (loaded D γ (splitLanes D z)) =
      loaded D γ (splitLanes D (shuffle D γ b z)) := by
  simp only [net,evalRaw_append,stage_loaded D hd γ b _ l hl,swap_loaded D γ _ l hl]
  apply congrArg (loaded D γ)
  change exchanged _ = (laneEquiv D) ((laneEquiv D).symm _)
  rw [Equiv.apply_symm_apply]
  simp [exchanged,toggle,readLane,delta,deltaFlag,exchange,laneEquiv]

end ShuffleWiring
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers SortToolbox.Engine ShuffleKernel
namespace ShuffleWiring
open SortToolbox (Wires)
attribute [local irreducible] build

lemma certs (D : FieldData) (hd : 2< D.q) (b f : Bool) (l : List Bool) (hl : l.length=D.labW) :
    Spec f b D.q (rankCount D) l (build f b D.q (rankCount D) l) := by
  have hL := OfferBounds.count_bounds D hd
  exact spec _ _ _ _ _ hd (by simpa [hl,pow_two] using ParityCircuit.q_sq_le_two_pow_labW D) hL.1 hL.2.1

lemma stage_valid {f b : Bool} {q L M : ℕ} {l : List Bool} {p : Wires × BState}
    (hp : Spec f b q L l p) (hm : p.2.1≤ M) : ∀ g∈stage f l M p, g.Valid (M+outSize l.length) 0 := by
  have hN : logical l.length< M := by have H := hp.fits; omega
  have hA (i : ℕ) (h : i∈targets f l) : i< M := (target_lt _ _ _ h).trans hN
  have hB (i : ℕ) (h : i∈temp l M) := temp_range l M i h
  have hO (i : ℕ) (h : i∈p.1) : i< M := (hp.out i h).trans_le hm
  have hs := valid_swapPairsRaw (fun i hi => (hA i hi).trans_le (Nat.le_add_right ..))
    (fun i hi => (hB i hi).2) (fun i hi j hj => ((hA i hi).trans_le (hB j hj).1).ne)
  have hc := valid_zipWith_cnot (fun i hi => (hO i hi).trans_le (Nat.le_add_right ..))
    (fun i hi => (hB i hi).2) (fun i hi j hj => ((hO i hi).trans_le (hB j hj).1).ne)
  have hg (g : RGate) (h : g∈p.2.2.reverse) := RGate.Valid_mono (hp.good g h) (hm.trans (Nat.le_add_right M (outSize l.length))) (Nat.zero_le _)
  intro g h
  simp only [stage,targetStage,List.mem_append] at h
  rcases h with ((h|((h|h)|h))|h)
  · exact hs _ h
  · exact hg _ h
  · exact hc _ h
  · exact hg _ (by simpa using h)
  · exact hs _ h

lemma net_valid (D : FieldData) (hd : 2< D.q) (b : Bool) (l : List Bool) (hl : l.length=D.labW) :
    ∀ g∈net b D.q (rankCount D) l, g.Valid (width b D.q (rankCount D) l) 0 := by
  let M := top b D.q (rankCount D) l
  have ha := certs D hd b true l hl
  have hb := certs D hd b false l hl
  have hN : logical l.length< M := lt_of_lt_of_le (Nat.lt_succ_self _) (ha.fits.trans (Nat.le_max_left _ _))
  have hw (f : Bool) (i : ℕ) (hi : i∈wires f l) : i< width b D.q (rankCount D) l := by
    have h := ((wires_all _ _ _).mp hi).2
    exact ((h.trans (src_end _ _)).trans hN).trans_le (Nat.le_add_right ..)
  intro g h
  simp only [net,List.mem_append] at h;rcases h with (h|h)|h
  · exact stage_valid ha (Nat.le_max_left _ _) _ h
  · exact stage_valid hb (Nat.le_max_right _ _) _ h
  · exact valid_swapPairsRaw (hw true) (hw false) (disjoint_wires l) g h

lemma width_bounds (D : FieldData) (hd : 2< D.q) (b : Bool) (l : List Bool) (hl : l.length=D.labW) :
    logical l.length ≤ width b D.q (rankCount D) l ∧
      width b D.q (rankCount D) l ≤ logical l.length+1+122*SortToolbox.allowance (10*l.length)+outSize l.length := by
  have ha := certs D hd b true l hl
  have hb := certs D hd b false l hl
  have h1 := ha.fits;have h2 := ha.width;have h3 := hb.width
  unfold width top;omega

lemma stage_len {f b : Bool} {q L M : ℕ} {l : List Bool} {p : Wires × BState} (hp : Spec f b q L l p) :
    (stage f l M p).length≤244*SortToolbox.allowance (10*l.length)+7*outSize l.length := by
  have hh := swapPairGates_length (targets f l) (temp l M) ((target_len f l).trans (temp_len l M).symm)
  simp only [stage,targetStage,List.length_append,hh,List.length_reverse,List.length_zipWith,hp.len,temp_len,target_len,min_self]
  have h := hp.size;omega

lemma gate_bound (D : FieldData) (hd : 2< D.q) (b : Bool) (l : List Bool) (hl : l.length=D.labW) :
    (circuit b D.q (rankCount D) l).length ≤ 24*(488*SortToolbox.allowance (10*l.length)+17*outSize l.length) := by
  let M := top b D.q (rankCount D) l
  have ha := stage_len (M:=M) (certs D hd b true l hl)
  have hb := stage_len (M:=M) (certs D hd b false l hl)
  have hc := swapPairGates_length (wires true l) (wires false l) ((wires_len true l).trans (wires_len false l).symm)
  apply (compileRaw_length_le ..).trans;apply Nat.mul_le_mul_left
  simp only [net,List.length_append,hc,wires_len]
  change (stage true l M _).length+(stage false l M _).length+3*lane l.length≤_
  unfold outSize at *;omega

lemma loaded_enc (D : FieldData) (γ : D.Lab) (z : Suffix D 0) :
    extendQ (ambientCode D 0 (γ,z))=loaded D γ (splitLanes D z) := by
  funext i
  have H := space D.labW
  by_cases hw : i< D.labW
  · rw [at_gamma _ _ _ _ hw]
    have hi : i< D.labW+suffixWidth D 0 := by omega
    simp only [extendQ,dif_pos hi,ambientCode,appendCode]
    rw [show (⟨i,hi⟩ : Fin (D.labW+suffixWidth D 0))=Fin.castAdd _ ⟨i,hw⟩ by rfl,Fin.append_left]
    rfl
  have hN : logical D.labW=D.labW+suffixWidth D 0 := rfl
  by_cases hi : i< D.labW+suffixWidth D 0
  · let j : Fin (suffixWidth D 0) := ⟨i-D.labW,by omega⟩
    have hE : (⟨i,hi⟩ : Fin (D.labW+suffixWidth D 0))=Fin.natAdd _ j := by apply Fin.ext;change i=D.labW+(i-D.labW);omega
    simp only [extendQ,dif_pos hi,ambientCode,appendCode,hE,Fin.append_right,id_eq]
    simp only [loaded,splitLanes,dif_neg hw]
    split_ifs <;> first | omega | skip
    all_goals apply congrArg z <;> apply Fin.ext <;> dsimp only [j]
    all_goals first | rfl | (change _=suffixWidth D 0-1;omega) | (change _=lane D.labW+_;omega) | (change _=2*lane D.labW+_;omega)
  · rw [at_high D γ _ i (by omega)];simp [extendQ,hi]

attribute [local irreducible] net width top in
lemma ket_action (D : FieldData) (hd : 2< D.q) (b : Bool) (l : List Bool) (hl : l.length=D.labW) (a : Ambient D 0) :
    let n := width b D.q (rankCount D) l
    act (circUnitary (circuit b D.q (rankCount D) l)) (ket (padTo n (ambientCode D 0 a))) =
      ket (padTo n (ambientCode D 0 (a.1,shuffle D a.1 b a.2))) := by
  rcases a with ⟨γ,z⟩
  let n := width b D.q (rankCount D) l
  have hx := (width_bounds D hd b l hl).1
  rw [hl] at hx
  change D.labW+suffixWidth D 0≤ n at hx
  have he (t : Suffix D 0) : extendQ (padTo n (ambientCode D 0 (γ,t)))=loaded D γ (splitLanes D t) := by
    rw [←loaded_enc];funext j;exact SortToolbox.inf_pad hx _ _
  dsimp only
  rw [circuit,act_compileRaw_ket _ (net_valid D hd b l hl)]
  congr 1;funext i
  change evalRaw (net b D.q (rankCount D) l) (extendQ (padTo n (ambientCode D 0 (γ,z)))) i.val=_
  rw [he,net_loaded D hd γ b l hl,←he]
  simp only [extendQ,dif_pos (show i.val<n from i.isLt)]
  rfl

end ShuffleWiring
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers SortToolbox SortToolbox.Engine ShuffleKernel
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open ZeroWordCircuit (unaryPow unaryPow_len unaryPow_pt)
namespace ShuffleWiring

@[fun_prop] lemma lw_pt {α : Type} [Coding α] {w : α → ℕ} (hw : Poly w) :
    Poly (fun a => lane (w a)) := by unfold lane;fun_prop
@[fun_prop] lemma logic_pt {α : Type} [Coding α] {w : α → ℕ} (hw : Poly w) :
    Poly (fun a => logical (w a)) := by simp only [logical,pow_two];fun_prop
@[fun_prop] lemma src_pt {α : Type} [Coding α] (f : Bool) {w : α → ℕ} (hw : Poly w) :
    Poly (fun a => source f (w a)) := by cases f <;> simp [source] <;> fun_prop
@[fun_prop] lemma dst_pt {α : Type} [Coding α] (f : Bool) {w : α → ℕ} (hw : Poly w) :
    Poly (fun a => dest f (w a)) := src_pt (!f) hw
@[fun_prop] lemma os_pt {α : Type} [Coding α] {w : α → ℕ} (hw : Poly w) :
    Poly (fun a => outSize (w a)) := by unfold outSize;fun_prop
@[fun_prop] lemma quad_pt {α : Type} [Coding α] {l : α → List Bool} (hl : Poly l) :
    Poly (fun a => quad (l a)) := by
  have he (v : List Bool) : quad v=(List.range 10).flatMap (fun _ => v) := by rfl
  simp only [he]
  exact Poly.list_flatMap (Poly.comp hl Poly.fst) (Automatic.Poly.const (List.range 10))
@[fun_prop] lemma ticks_pt {α : Type} [Coding α] {l : α → List Bool} (hl : Poly l) :
    Poly (fun a => ticks (l a)) := by unfold ticks;fun_prop
@[fun_prop] lemma padded_pt {α : Type} [Coding α] {l : α → List Bool} {o n z : α → ℕ}
    (hl : Poly l) (ho : Poly o) (hn : Poly n) (hz : Poly z) :
    Poly (fun a => paddedInput (l a) (o a) (n a) (z a)) := by
  unfold paddedInput
  apply Poly.list_map _ (SortToolbox.indices_pt hl)
  apply Poly.ite_prop <;> fun_prop
@[fun_prop] lemma input_pt {α : Type} [Coding α] (f : Bool) {l : α → List Bool} (hl : Poly l) :
    Poly (fun a => input f (l a)) := by unfold input;fun_prop
lemma outAt_pt {α : Type} [Coding α] {w z j : α → ℕ} {t : α → Table}
    (hw : Poly w) (hz : Poly z) (hj : Poly j) (ht : Poly t) :
    Poly (fun a => outAt (w a) (z a) (t a) (j a)) := by
  have get {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
      Poly (fun x => (((t x)[a x]?.getD [])[b x]?).getD (z x)) :=
    lookup_pt (Poly.list_getD_comp [] ht ha) hb hz
  unfold outAt
  exact Poly.ite_prop (by fun_prop) (get (nat_div_comp hj hw) (nat_mod_comp hj hw))
    (Poly.ite_prop (by fun_prop) hz (get (Automatic.Poly.const 3) (Automatic.Poly.const 0)))
@[fun_prop] lemma view_pt {α : Type} [Coding α] {l : α → List Bool} {z : α → ℕ} {t : α → Table}
    (hl : Poly l) (hz : Poly z) (ht : Poly t) : Poly (fun a => outView (l a) (z a) (t a)) := by
  unfold outView
  exact Poly.list_map (outAt_pt (Poly.comp (f := fun x => (l x).length) (Poly.comp Poly.list_length hl) Poly.fst)
    (Poly.comp hz Poly.fst) Poly.snd (Poly.comp ht Poly.fst)) (SortToolbox.indices_pt (ticks_pt hl))

@[fun_prop] lemma builder_pt {α : Type} [Coding α] (f b : Bool) {q L : α → ℕ} {l : α → List Bool}
    (hq : Poly q) (hL : Poly L) (hl : Poly l) : Poly (fun a => build f b (q a) (L a) (l a)) := by
  let z := fun a => logical (l a).length
  have hz : Poly z := logic_pt (Poly.comp Poly.list_length hl)
  let p := fun a => runProg (q a) (quad (l a)) (z a) ((ops f b).map (lower (L a))) (input f (l a)) (z a+1,[])
  have hp : Poly p := prog_poly (ops f b) hq hL (quad_pt hl) hz (input_pt f hl) (by fun_prop)
  have ht := SortToolbox.outputs_pt (indices f) (Poly.comp (f := @Prod.fst Table BState) Poly.fst hp) (zeros_pt (quad_pt hl) hz)
  exact Poly.pair (view_pt hl hz ht) (Poly.comp (f := @Prod.snd Table BState) Poly.snd hp)

@[fun_prop] lemma high_pt {α : Type} [Coding α] (b : Bool) {q L : α → ℕ} {l : α → List Bool}
    (hq : Poly q) (hL : Poly L) (hl : Poly l) : Poly (fun a => top b (q a) (L a) (l a)) := by unfold top;fun_prop
@[fun_prop] lemma width_pt {α : Type} [Coding α] (b : Bool) {q L : α → ℕ} {l : α → List Bool}
    (hq : Poly q) (hL : Poly L) (hl : Poly l) : Poly (fun a => width b (q a) (L a) (l a)) := by unfold width;fun_prop
@[fun_prop] lemma targetAt_pt {α : Type} [Coding α] (f : Bool) {w i : α → ℕ} (hw : Poly w) (hi : Poly i) :
    Poly (fun a => targetAt f (w a) (i a)) := by unfold targetAt;apply Poly.ite_prop <;> fun_prop
@[fun_prop] lemma targets_pt {α : Type} [Coding α] (f : Bool) {l : α → List Bool} (hl : Poly l) :
    Poly (fun a => targets f (l a)) := by
  unfold targets
  apply Poly.list_map _ (SortToolbox.indices_pt (ticks_pt hl));apply targetAt_pt <;> fun_prop
@[fun_prop] lemma temp_pt {α : Type} [Coding α] {l : α → List Bool} {M : α → ℕ} (hl : Poly l) (hm : Poly M) :
    Poly (fun a => temp (l a) (M a)) := by
  unfold temp; apply Poly.list_map _ (SortToolbox.indices_pt (ticks_pt hl));fun_prop
@[fun_prop] lemma wires_pt {α : Type} [Coding α] (f : Bool) {l : α → List Bool} (hl : Poly l) :
    Poly (fun a => wires f (l a)) := by
  unfold wires;apply Poly.list_map _ (SortToolbox.indices_pt (list_tail_comp (ticks_pt hl)));fun_prop
@[fun_prop] lemma pairs_pt {α : Type} [Coding α] {a b : α → List ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => swapPairsRaw (a x) (b x)) := by simp only [←swapPairsRawP_eq];fun_prop
@[fun_prop] lemma copy_pt {α : Type} [Coding α] {a b : α → List ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => List.zipWith rgCnot (a x) (b x)) := by
  have he (a b : List ℕ) : List.zipWith rgCnot a b=(a.zip b).map (fun p => rgCnot p.1 p.2) := by
    induction a generalizing b with
    | nil => simp
    | cons x xs ih => cases b <;> simp [List.zip_cons_cons,ih]
  simp only [he];fun_prop
@[fun_prop] lemma stage_pt {α : Type} [Coding α] (f : Bool) {l : α → List Bool} {M : α → ℕ} {p : α → Wires × BState}
    (hl : Poly l) (hm : Poly M) (hp : Poly p) : Poly (fun a => stage f (l a) (M a) (p a)) := by unfold stage targetStage;fun_prop
@[fun_prop] lemma net_pt {α : Type} [Coding α] (b : Bool) {q L : α → ℕ} {l : α → List Bool}
    (hq : Poly q) (hL : Poly L) (hl : Poly l) : Poly (fun a => net b (q a) (L a) (l a)) := by unfold net;fun_prop

def budget (l : List Bool) : List Bool := l ++ unaryPow (false::false::l) 2 ++ ticks l ++
  (List.range 7808).flatMap (fun _ => unaryPow (false::quad l) 2) ++ [false,false,false,false,false]
lemma budget_len (l : List Bool) :
    (budget l).length=logical l.length+outSize l.length+122*allowance (10*l.length)+5 := by
  simp only [budget,List.length_append,flat_const,List.length_range,unaryPow_len,List.length_cons,
    List.length_nil,ticks_len,quad_len,logical,allowance];ring
lemma budget_pt {α : Type} [Coding α] {l : α → List Bool} (hl : Poly l) : Poly (fun a => budget (l a)) := by
  have hsq := unaryPow_pt (list_cons_comp (Automatic.Poly.const false) (quad_pt hl)) 2
  have hr := Poly.list_flatMap (f := fun (a : α) (_ : ℕ) => unaryPow (false::quad (l a)) 2)
    (Poly.comp (f := fun a => unaryPow (false::quad (l a)) 2) hsq Poly.fst) (Automatic.Poly.const (List.range 7808))
  have hu := unaryPow_pt (list_cons_comp (Automatic.Poly.const false) (list_cons_comp (Automatic.Poly.const false) hl)) 2
  unfold budget;fun_prop

def printer (b : Bool) (xs : Str) : Str :=
  let l := Fields.tape xs
  let q := Fields.qRaw xs
  let L := CoinPrint.rankRaw q
  let W := width b q L l
  let gs := compileRawP W (net b q L l)
  let cap := budget l ++ gs.map (fun _ => false)
  encNatCap cap W ++ encRawLayerP cap gs

lemma printer_pt (b : Bool) : PolyTimeComputable (printer b) := by
  apply Fields.polyTime_of_automatic_str
  have hl := Fields.tape_pt
  have hq := Fields.poly_qRaw
  have hL := Poly.comp CoinPrint.rankRaw_poly hq
  have hw := width_pt b hq hL hl
  have hg := compileRawP_poly_comp hw (net_pt b hq hL hl)
  have hc := list_append_comp (budget_pt hl)
    (Poly.list_map (f := fun (_ : Str) (_ : RawInstr) => false) (Automatic.Poly.const false) hg)
  exact list_append_comp (encNatCap_poly_comp hc hw) (encRawLayerP_poly_comp hc hg)

lemma printer_correct (D : FieldData) (hd : 2< D.q) (b : Bool) (k : ℕ) :
    let l := Fields.tape (D.encData++encNat k)
    printer b (D.encData++encNat k)=encNat (width b D.q (rankCount D) l) ++ encLayer (circuit b D.q (rankCount D) l) := by
  let l := Fields.tape (D.encData++encNat k)
  let W := width b D.q (rankCount D) l
  let C := circuit b D.q (rankCount D) l
  let cap := budget l ++ (compileRawP W (net b D.q (rankCount D) l)).map (fun _ => false)
  have hl : l.length=D.labW := Fields.tape_width D k
  have hw := (width_bounds D hd b l hl).2
  have hcap : W+4≤ cap.length := by dsimp only [cap];rw [List.length_append,budget_len];dsimp [W];omega
  have hg : C.length≤ cap.length := by
    dsimp only [cap];rw [List.length_append,List.length_map,←compileRawP_eq,List.length_map];exact Nat.le_add_left ..
  dsimp only;unfold printer;dsimp only
  rw [Fields.qRaw_encData D k,CoinPrint.rankRaw_eq D hd]
  change encNatCap cap W ++ encRawLayerP cap (compileRawP W (net b D.q (rankCount D) l))=_
  rw [encNatCap_eq cap _ (by omega),←compileRawP_eq]
  change encNat W ++ encRawLayerP cap (C.map rawOfInstr)=encNat W ++ encLayer C
  rw [encRawLayerP_eq cap hcap _ hg]

end ShuffleWiring
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.Exceptional.Offers
namespace ShuffleWiring

lemma blocks (D : FieldData) (b : Bool) : subMat (fun γ => permMat (shuffle D γ b)) =
    permMat (fun x : Ambient D 0 => (x.1,shuffle D x.1 b x.2)) := by
  ext ⟨g,z⟩ ⟨g',z'⟩
  by_cases h : g=g'
  · subst g';simp [subMat,permMat]
  · simp [subMat,permMat,h]

theorem uniform (b : Bool) : Offers.Implements (fun D γ => permMat (shuffle D γ b)) := by
  let l := fun (D : FieldData) (k : ℕ) => SortToolbox.Fields.tape (D.encData++encNat k)
  have hl (D : FieldData) (k : ℕ) : (l D k).length=D.labW := SortToolbox.Fields.tape_width _ _
  refine ⟨fun D k => width b D.q (rankCount D) (l D k),fun D k => circuit b D.q (rankCount D) (l D k),
    printer b,400000000,printer_pt b,fun D hd k => printer_correct D hd b k,?_,?_⟩
  · intro D hd k
    let N := Nat.log 2 D.q+k+2
    have hn : 2≤ N := by dsimp [N];omega
    have hw := SortToolbox.labW_le_two_log2_q_add_two D
    have h1 : 10*(l D k).length+1≤21*N := by rw [hl];dsimp [N];omega
    have hs := Nat.pow_le_pow_left h1 2
    have h2 : (l D k).length≤2*N := by rw [hl];dsimp [N];omega
    have hh := gate_bound D hd b _ (hl D k)
    have hnn : N≤ N^2 := Nat.le_self_pow (by decide) _
    change _≤400000000*N^400000000
    apply hh.trans
    calc _≤400000000*N^2 := by
           unfold SortToolbox.allowance outSize lane
           nlinarith
         _≤_ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 2≤400000000))
  · intro D hd k
    have hw := (width_bounds D hd b (l D k) (hl D k)).1
    have hL : logical (l D k).length=D.labW+suffixWidth D 0 := by rw [hl];rfl
    rw [hL] at hw
    refine ⟨hw,hw,?_⟩
    dsimp only;rw [blocks]
    apply SortToolbox.Linear.implements_of_act_ket_perm _ _ _ _ _ (by positivity)
    exact ket_action D hd b _ (hl D k)

end ShuffleWiring
end

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms in
theorem solution (b : Bool) : Offers.Implements (fun D γ => permMat (Offers.shuffle D γ b)) := ShuffleWiring.uniform b
