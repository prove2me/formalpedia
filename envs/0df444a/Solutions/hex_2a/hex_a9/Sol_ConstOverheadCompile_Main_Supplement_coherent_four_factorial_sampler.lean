-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.coherent_four_factorial_sampler
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-08T03:57:28.386511+00:00
-- url     : https://prove2.me/submissions/7604efe4-0c78-403e-87d0-6a389d661f4d

import Mathlib
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
import Theorems.hex_e6.hex_a4.Thm_ConstOverheadCompile_Main_Supplement_four_factorial_sampler
import Theorems.hex_f8.hex_8e.Thm_ConstOverheadCompile_Main_Supplement_clean_boolean_compile


open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
namespace Lemma13Helper

/-! ### Part 1: General circuit combinators, `embedCircuit`, `adjointCircuit`, and basis actions -/

lemma circuit_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).unitary = c₂.unitary * c₁.unitary := by
  simp [Circuit.unitary]

lemma circuit_size_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).size = c₁.size + c₂.size := List.length_append

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  ext i; simp [act, Matrix.mulVec_mulVec]

lemma act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) v = v := by
  ext i; simp [act]

lemma act_vsmul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    act A (c • v) = c • act A v := by
  ext i; simp [act, Matrix.mulVec_smul]

lemma act_vadd {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act A (u + v) = act A u + act A v := by
  ext i; simp [act, Matrix.mulVec_add]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (t : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ i ∈ t, f i) = ∑ i ∈ t, act A (f i) := by
  ext y
  simp [act, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma embedOp_star {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp M w) = embedOp (star M) w := by
  ext y z
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, embedOp, Matrix.of_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · have h' : ∀ a : Fin n, a ∉ Set.range w → z a = y a := fun a ha => (h a ha).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ a : Fin n, a ∉ Set.range w → z a = y a := fun h' => h (fun a ha => (h' a ha).symm)
    rw [if_neg h', if_neg h, star_zero]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h]
    let lift : Qubits k → Qubits n := fun u a =>
      if ha : a ∈ Set.range w then u (Classical.choose ha) else y a
    have hlift_comp : ∀ u : Qubits k, lift u ∘ w = u := by
      intro u; funext i
      have hi : w i ∈ Set.range w := ⟨i, rfl⟩
      simp only [Function.comp_apply, lift, hi, ↓reduceDIte]
      exact congrArg u (w.injective (Classical.choose_spec hi))
    have hlift_off : ∀ u : Qubits k, ∀ a : Fin n, a ∉ Set.range w → y a = lift u a := by
      intro u a ha; dsimp [lift]; rw [dif_neg ha]
    have hlift_off2 : ∀ u : Qubits k, ∀ a : Fin n, a ∉ Set.range w → lift u a = z a := by
      intro u a ha; dsimp [lift]; rw [dif_neg ha]; exact h a ha
    have hlift_inj : Function.Injective lift := by
      intro u₁ u₂ hu
      have := congrArg (fun f => f ∘ w) hu
      simpa [hlift_comp] using this
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
      apply Finset.sum_congr rfl
      intro u _
      rw [if_pos (hlift_off u), if_pos (hlift_off2 u), hlift_comp u]
    · intro x _ hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hx
      by_cases hx1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx (x ∘ w); funext a
        by_cases ha : a ∈ Set.range w
        · simp only [lift, ha, ↓reduceDIte, Function.comp_apply]
          rw [Classical.choose_spec ha]
        · simp only [lift, ha, ↓reduceDIte]; exact hx1 a ha
      · rw [if_neg hx1, zero_mul]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
    · have hx2 : ¬ ∀ a : Fin n, a ∉ Set.range w → x a = z a := by
        intro hx2; apply h; intro a ha; exact (hx1 a ha).trans (hx2 a ha)
      rw [if_neg hx2, mul_zero]
    · rw [if_neg hx1, zero_mul]

lemma embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a
  · rw [if_pos h]
    have h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a := by
      intro a ha; apply h; rintro ⟨i, hi⟩; exact ha ⟨w i, hi⟩
    have h2 : ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b := by
      intro b hb; apply h; rintro ⟨i, hi⟩; exact hb ⟨i, e.injective hi⟩
    rw [if_pos h1, if_pos h2]; rfl
  · rw [if_neg h]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · rw [if_pos h1]
      have h2 : ¬ ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b := by
        intro h2; apply h; intro a ha
        by_cases hae : a ∈ Set.range e
        · rcases hae with ⟨b, rfl⟩
          exact h2 b (fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩)
        · exact h1 a hae
      rw [if_neg h2]
    · rw [if_neg h1]

def embedCircuit {S : Set Gate} {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit S m) : Circuit S n :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans e⟩

lemma embedCircuit_size {S : Set Gate} {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit S m) :
    (embedCircuit e c).size = c.size := List.length_map _

lemma embedCircuit_unitary {S : Set Gate} {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit S m) :
    (embedCircuit e c).unitary = embedOp c.unitary e := by
  induction c with
  | nil => simp [embedCircuit, Circuit.unitary, embedOp_one]
  | cons g gs ih =>
    simp only [embedCircuit, List.map_cons, Circuit.unitary, List.reverse_cons, List.prod_append,
      List.prod_singleton] at ih ⊢
    rw [ih, ← embedOp_trans, ← embedOp_mul]

lemma star_hadamard : star hadamard = hadamard := by
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hadamard, Matrix.of_apply]
  cases a <;> cases b <;> simp

lemma star_cnot : star cnot = cnot := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, cnot, Matrix.of_apply]
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp

lemma gateT_pow_seven : gateT ^ 7 = star gateT := by
  have hpow : ∀ k : ℕ, gateT ^ k = Matrix.diagonal (fun a : Bool =>
      if a then (Complex.exp (Complex.I * Real.pi / 4)) ^ k else 1) := by
    intro k
    induction k with
    | zero =>
      ext a b; cases a <;> cases b <;> simp [Matrix.diagonal]
    | succ m ih =>
      rw [pow_succ, ih]
      ext a b
      simp only [gateT, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with hab ha
      · subst hab; rw [pow_succ]
      · simp
      · rfl
  rw [hpow 7]
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, gateT, Matrix.diagonal_apply]
  cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, star_zero, star_one]
  rw [Complex.star_def, ← Complex.exp_nat_mul, ← Complex.exp_conj]
  rw [show (starRingEnd ℂ) (Complex.I * ↑Real.pi / 4) = -(Complex.I * ↑Real.pi / 4) by
    simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨1, ?_⟩
  push_cast
  ring

lemma gateT_mul_star : gateT * star gateT = 1 := by
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, gateT,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  cases a <;> cases b <;> simp
  rw [← Complex.exp_conj, ← Complex.exp_add]
  rw [show Complex.I * ↑Real.pi / 4 + (starRingEnd ℂ) (Complex.I * ↑Real.pi / 4) = 0 by
    simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring]
  exact Complex.exp_zero

lemma cnot_mul_self : cnot * cnot = 1 := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [cnot, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp

lemma CliffordT_gate_unitary {g : Gate} (hg : g ∈ CliffordT) :
    g.mat ∈ Matrix.unitaryGroup (Qubits g.arity) ℂ := by
  rcases hg with rfl | rfl | rfl
  · rw [Matrix.mem_unitaryGroup_iff]
    change (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
      star (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (hadamard * star hadamard) (y 0) (z 0) = (1 : Matrix Bool Bool ℂ) (y 0) (z 0) := by
      rw [star_hadamard, hadamard_mul_self]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 1, hadamard (y 0) (x 0) * star (hadamard (z 0) (x 0)) =
        ∑ b : Bool, hadamard (y 0) b * star (hadamard (z 0) b) := by
      let e : Qubits 1 ≃ Bool :=
        { toFun := fun x => x 0, invFun := fun b _ => b,
          left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
      exact Equiv.sum_comp e (fun b => hadamard (y 0) b * star (hadamard (z 0) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_one] using hmul
  · rw [Matrix.mem_unitaryGroup_iff]
    change (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
      star (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (gateT * star gateT) (y 0) (z 0) = (1 : Matrix Bool Bool ℂ) (y 0) (z 0) := by
      rw [gateT_mul_star]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 1, gateT (y 0) (x 0) * star (gateT (z 0) (x 0)) =
        ∑ b : Bool, gateT (y 0) b * star (gateT (z 0) b) := by
      let e : Qubits 1 ≃ Bool :=
        { toFun := fun x => x 0, invFun := fun b _ => b,
          left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
      exact Equiv.sum_comp e (fun b => gateT (y 0) b * star (gateT (z 0) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_one] using hmul
  · rw [Matrix.mem_unitaryGroup_iff]
    change (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))) *
      star (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))) = 1
    ext y z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul : (cnot * star cnot) (y 0, y 1) (z 0, z 1) =
        (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) (y 0, y 1) (z 0, z 1) := by
      rw [star_cnot, cnot_mul_self]
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ x : Qubits 2, cnot (y 0, y 1) (x 0, x 1) * star (cnot (z 0, z 1) (x 0, x 1)) =
        ∑ b : Bool × Bool, cnot (y 0, y 1) b * star (cnot (z 0, z 1) b) := by
      let e : Qubits 2 ≃ Bool × Bool :=
        { toFun := fun x => (x 0, x 1),
          invFun := fun p i => if i = 0 then p.1 else p.2,
          left_inv := fun x => by funext i; fin_cases i <;> rfl,
          right_inv := fun ⟨_, _⟩ => rfl }
      exact Equiv.sum_comp e (fun b => cnot (y 0, y 1) b * star (cnot (z 0, z 1) b))
    rw [hsum]
    simpa [Matrix.one_apply, funext_iff, Fin.forall_fin_two] using hmul

lemma embedOp_mem_unitaryGroup {k n : ℕ} {M : Matrix (Qubits k) (Qubits k) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, embedOp_star, ← embedOp_mul,
    Matrix.mem_unitaryGroup_iff.mp hM, embedOp_one]

lemma cliffordT_circuit_unitary {n : ℕ} (c : Circuit CliffordT n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil => simp [Circuit.unitary]
  | cons g gs ih =>
    simp only [Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton] at ih ⊢
    exact Submonoid.mul_mem _ ih (embedOp_mem_unitaryGroup (CliffordT_gate_unitary g.mem) g.wires)

open scoped Classical in
noncomputable def adjointGate {n : ℕ} (g : GateApp CliffordT n) : Circuit CliffordT n :=
  if g.gate = Gate.ofMatrix1 gateT then List.replicate 7 g else [g]

lemma adjointGate_size {n : ℕ} (g : GateApp CliffordT n) :
    (adjointGate g).size  ≤  7 := by
  unfold adjointGate
  split_ifs <;> simp [Circuit.size]

lemma adjointGate_unitary {n : ℕ} (g : GateApp CliffordT n) :
    (adjointGate g).unitary = star (embedOp g.gate.mat g.wires) := by
  unfold adjointGate
  rw [embedOp_star]
  split_ifs with hT
  · simp only [Circuit.unitary, List.map_replicate, List.reverse_replicate, List.prod_replicate]
    have hpow : ∀ m : ℕ, (embedOp g.gate.mat g.wires) ^ m = embedOp (g.gate.mat ^ m) g.wires := by
      intro m
      induction m with
      | zero => simp [embedOp_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← embedOp_mul]
    rw [hpow 7]
    congr 1
    rcases g with ⟨gate, mem, wires⟩
    dsimp at hT ⊢
    subst hT
    have hsub : ∀ m : ℕ, (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) ^ m =
        (gateT ^ m).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
      intro m
      induction m with
      | zero =>
        ext y z
        simp only [pow_zero, Matrix.one_apply, Matrix.submatrix_apply, funext_iff, Fin.forall_fin_one]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        ext y z
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        let e : Qubits 1 ≃ Bool :=
          { toFun := fun x => x 0, invFun := fun b _ => b,
            left_inv := fun x => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
        exact Equiv.sum_comp e (fun b => (gateT ^ k) (y 0) b * gateT b (z 0))
    exact (hsub 7).trans (by rw [gateT_pow_seven]; rfl)
  · simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton]
    congr 1
    rcases g with ⟨gate, mem, wires⟩
    dsimp at hT ⊢
    rcases mem with rfl | rfl | rfl
    · change hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) =
        star (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
      ext y z
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact (congrFun (congrFun star_hadamard (y 0)) (z 0)).symm
    · exact absurd rfl hT
    · change cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)) =
        star (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
      ext y z
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact (congrFun (congrFun star_cnot (y 0, y 1)) (z 0, z 1)).symm

noncomputable def adjointCircuit {n : ℕ} (c : Circuit CliffordT n) : Circuit CliffordT n :=
  (c.map adjointGate).reverse.flatten

lemma adjointCircuit_size {n : ℕ} (c : Circuit CliffordT n) :
    (adjointCircuit c).size  ≤  7 * c.size := by
  induction c with
  | nil => simp [adjointCircuit, Circuit.size]
  | cons g gs ih =>
    simp only [adjointCircuit, List.map_cons, List.reverse_cons, List.flatten_append,
      List.flatten_singleton, Circuit.size, List.length_append, List.length_cons] at ih ⊢
    have h1 := adjointGate_size g
    simp only [Circuit.size] at h1
    omega

lemma adjointCircuit_unitary {n : ℕ} (c : Circuit CliffordT n) :
    (adjointCircuit c).unitary = star c.unitary := by
  induction c with
  | nil => simp [adjointCircuit, Circuit.unitary]
  | cons g gs ih =>
    simp only [adjointCircuit, List.map_cons, List.reverse_cons, List.flatten_append,
      List.flatten_singleton] at ih ⊢
    rw [circuit_unitary_append, ih, adjointGate_unitary]
    simp only [Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, star_mul]

lemma act_adjoint_of_act_ket {n : ℕ} (c : Circuit CliffordT n) (z_in z_out : Qubits n)
    (h : act c.unitary (ket z_in) = ket z_out) :
    act (adjointCircuit c).unitary (ket z_out) = ket z_in := by
  rw [adjointCircuit_unitary, ← h, ← act_mul,
    Matrix.mem_unitaryGroup_iff'.mp (cliffordT_circuit_unitary c), act_one]

lemma act_ket_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (z : ι) :
    act M (ket z) = WithLp.toLp 2 (fun y => M y z) := by
  ext y
  simp [act, ket]

lemma act_embedOp_ket_phase {k N : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin N) (z : Qubits N) (α : ℂ)
    (hM : act M (ket (z ∘ w)) = α • ket (z ∘ w)) :
    act (embedOp M w) (ket z) = α • ket z := by
  rw [act_ket_eq]
  ext y
  have hentry : M (y ∘ w) (z ∘ w) = (α • ket (z ∘ w)) (y ∘ w) := by
    have := congrArg (fun v => v (y ∘ w)) hM
    simpa [act, ket, Matrix.mulVec, dotProduct] using this
  simp only [embedOp, Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket, PiLp.single_apply] at hentry ⊢
  by_cases hyz : y = z
  · subst hyz; simp [hentry]
  · rw [if_neg hyz, mul_zero]
    split_ifs with h1
    · rw [hentry]
      have hne : y ∘ w ≠ z ∘ w := by
        intro h; apply hyz; funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩; exact congrFun h i
        · exact h1 a ha
      simp [hne]
    · rfl

lemma act_embedOp_ket_basis {k N : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin N) (z z' : Qubits N)
    (hoff : ∀ a : Fin N, a ∉ Set.range w → z' a = z a)
    (hM : act M (ket (z ∘ w)) = ket (z' ∘ w)) :
    act (embedOp M w) (ket z) = ket z' := by
  rw [act_ket_eq]
  ext y
  have hentry : M (y ∘ w) (z ∘ w) = ket (z' ∘ w) (y ∘ w) := by
    have := congrArg (fun v => v (y ∘ w)) hM
    simpa [act, ket, Matrix.mulVec, dotProduct] using this
  simp only [embedOp, Matrix.of_apply, ket, PiLp.single_apply] at hentry ⊢
  by_cases hyz : y = z'
  · subst hyz
    rw [if_pos (fun a ha => hoff a ha), if_pos rfl, hentry, if_pos rfl]
  · rw [if_neg hyz]
    split_ifs with h1
    · rw [hentry]
      have hne : y ∘ w ≠ z' ∘ w := by
        intro h; apply hyz; funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩; exact congrFun h i
        · exact (h1 a ha).trans (hoff a ha).symm
      rw [if_neg hne]
    · rfl

/-! ### Part 2: Elementary `CliffordT` gadgets (`X`, `Z`, `CNOT`, `CCZ`, `Toffoli`) -/

def emb1 {n : ℕ} (w : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => w, fun i j _ => by fin_cases i; fin_cases j; rfl⟩

def emb2 {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then c else t, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

noncomputable def gateH {n : ℕ} (w : Fin n) : GateApp CliffordT n :=
  ⟨Gate.ofMatrix1 hadamard, by simp [CliffordT], emb1 w⟩

noncomputable def gateTApp {n : ℕ} (w : Fin n) : GateApp CliffordT n :=
  ⟨Gate.ofMatrix1 gateT, by simp [CliffordT], emb1 w⟩

def gateCNOT {n : ℕ} (c t : Fin n) (hct : c ≠ t) : GateApp CliffordT n :=
  ⟨Gate.ofMatrix2 cnot, by simp [CliffordT], emb2 c t hct⟩

lemma act_gateT_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (Circuit.unitary [gateTApp w]) (ket z) =
      (if z w then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket z := by
  rw [act_ket_eq]
  ext y
  simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    gateTApp, embedOp, Matrix.of_apply, Gate.ofMatrix1, Matrix.submatrix_apply, Function.comp_apply,
    gateT, Matrix.diagonal_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ket, PiLp.single_apply]
  have hemb : emb1 w 0 = w := rfl
  by_cases hyz : y = z
  · subst hyz; simp [hemb]
  · rw [if_neg hyz, mul_zero]
    split_ifs with h1 h2
    · exfalso; apply hyz; funext a
      rw [hemb] at h2
      by_cases haw : a = w
      · subst haw; exact h2
      · exact h1 a (by rintro ⟨i, hi⟩; exact haw hi.symm)
    · exfalso; apply hyz; funext a
      rw [hemb] at h2
      by_cases haw : a = w
      · subst haw; exact h2
      · exact h1 a (by rintro ⟨i, hi⟩; exact haw hi.symm)
    · rfl
    · rfl

lemma act_gateT_pow_ket {n : ℕ} (w : Fin n) (m : ℕ) (z : Qubits n) :
    act (Circuit.unitary (List.replicate m (gateTApp w))) (ket z) =
      (if z w then (Complex.exp (Complex.I * Real.pi / 4)) ^ m else 1) • ket z := by
  induction m with
  | zero => simp [Circuit.unitary, act_one]
  | succ k ih =>
    rw [List.replicate_succ, show gateTApp w :: List.replicate k (gateTApp w) =
      [gateTApp w] ++ List.replicate k (gateTApp w) from rfl,
      circuit_unitary_append, act_mul, act_gateT_ket, act_vsmul, ih, smul_smul]
    cases z w <;> simp [pow_succ']

lemma act_gateZ_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (Circuit.unitary (List.replicate 4 (gateTApp w))) (ket z) =
      (if z w then (-1 : ℂ) else 1) • ket z := by
  rw [act_gateT_pow_ket]
  cases z w
  · simp
  · simp only [↓reduceIte, ← Complex.exp_nat_mul]
    push_cast
    rw [show (4 : ℂ) * (Complex.I * ↑Real.pi / 4) = ↑Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]

lemma act_cnot_ket {n : ℕ} (c t : Fin n) (hct : c ≠ t) (z : Qubits n) :
    act (Circuit.unitary [gateCNOT c t hct]) (ket z) =
      ket (Function.update z t (xor (z t) (z c))) := by
  rw [act_ket_eq]
  ext y
  simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    gateCNOT, embedOp, Matrix.of_apply, Gate.ofMatrix2, Matrix.submatrix_apply, Function.comp_apply,
    cnot, ket, PiLp.single_apply]
  have hemb0 : emb2 c t hct 0 = c := rfl
  have hemb1 : emb2 c t hct 1 = t := rfl
  by_cases hy : y = Function.update z t (xor (z t) (z c))
  · subst hy
    rw [if_pos rfl]
    have h1 : ∀ a : Fin n, a ∉ Set.range (emb2 c t hct) →
        Function.update z t (xor (z t) (z c)) a = z a := by
      intro a ha
      have hat : a ≠ t := fun h => ha ⟨1, h.symm⟩
      simp [Function.update_of_ne hat]
    rw [if_pos h1, hemb0, hemb1]
    simp [Function.update_self, Function.update_of_ne hct]
  · rw [if_neg hy]
    split_ifs with h1 h2
    · exfalso; apply hy; funext a
      rw [hemb0, hemb1] at h2
      by_cases hat : a = t
      · subst hat; simp [Function.update_self, h2.2]
      · simp only [Function.update_of_ne hat]
        by_cases hac : a = c
        · subst hac; exact h2.1
        · apply h1 a
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hac hi.symm
          · exact hat hi.symm
    · rfl
    · rfl

lemma act_gateH_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (Circuit.unitary [gateH w]) (ket z) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update z w false) +
          (if z w then (-1 : ℂ) else 1) • ket (Function.update z w true)) := by
  rw [act_ket_eq]
  ext y
  simp only [Circuit.unitary, List.map_singleton, List.reverse_singleton, List.prod_singleton,
    gateH, embedOp, Matrix.of_apply, Gate.ofMatrix1, Matrix.submatrix_apply, Function.comp_apply,
    hadamard, WithLp.ofLp_smul, WithLp.ofLp_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket, PiLp.single_apply]
  have hemb : emb1 w 0 = w := rfl
  by_cases hoff : ∀ a : Fin n, a ∉ Set.range (emb1 w) → y a = z a
  · rw [if_pos hoff, hemb]
    have hy_eq : y = Function.update z w (y w) := by
      funext a
      by_cases haw : a = w
      · subst haw; simp
      · rw [Function.update_of_ne haw]; exact hoff a (by rintro ⟨i, hi⟩; exact haw hi.symm)
    cases hyw : y w
    · have hne : y ≠ Function.update z w true := by
        intro h; have := congrFun h w; simp [hyw] at this
      have heq : y = Function.update z w false := by rw [hy_eq, hyw]
      rw [if_pos heq, if_neg hne]
      cases z w <;> simp
    · have hne : y ≠ Function.update z w false := by
        intro h; have := congrFun h w; simp [hyw] at this
      have heq : y = Function.update z w true := by rw [hy_eq, hyw]
      rw [if_neg hne, if_pos heq]
      cases z w <;> simp
  · rw [if_neg hoff]
    have hne1 : y ≠ Function.update z w false := by
      intro h; apply hoff; intro a ha
      have haw : a ≠ w := fun h' => ha ⟨0, h'.symm⟩
      rw [h, Function.update_of_ne haw]
    have hne2 : y ≠ Function.update z w true := by
      intro h; apply hoff; intro a ha
      have haw : a ≠ w := fun h' => ha ⟨0, h'.symm⟩
      rw [h, Function.update_of_ne haw]
    rw [if_neg hne1, if_neg hne2]; simp

noncomputable def gateXCircuit {n : ℕ} (w : Fin n) : Circuit CliffordT n :=
  [gateH w] ++ List.replicate 4 (gateTApp w) ++ [gateH w]

lemma gateXCircuit_size {n : ℕ} (w : Fin n) : (gateXCircuit w).size = 6 := by
  simp [gateXCircuit, Circuit.size]

lemma act_gateX_ket {n : ℕ} (w : Fin n) (z : Qubits n) :
    act (gateXCircuit w).unitary (ket z) = ket (Function.update z w (!z w)) := by
  unfold gateXCircuit
  simp only [circuit_unitary_append, act_mul, act_gateH_ket, act_vsmul, act_vadd, act_gateZ_ket,
    Function.update_self, Bool.false_eq_true, ↓reduceIte, one_smul, Function.update_idem]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    norm_cast
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  cases hzw : z w
  · ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    linear_combination (ket (Function.update z w true) y * 2) * hsq
  · ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Bool.not_true, ↓reduceIte]
    linear_combination (ket (Function.update z w false) y * 2) * hsq

noncomputable def cczCircuit {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit CliffordT n :=
  [gateTApp a] ++ [gateTApp b] ++ [gateTApp c] ++
  [gateCNOT a b hab] ++ List.replicate 7 (gateTApp b) ++ [gateCNOT a b hab] ++
  [gateCNOT a c hac] ++ List.replicate 7 (gateTApp c) ++ [gateCNOT a c hac] ++
  [gateCNOT b c hbc] ++ List.replicate 7 (gateTApp c) ++ [gateCNOT b c hbc] ++
  [gateCNOT a c hac] ++ [gateCNOT b c hbc] ++ [gateTApp c] ++ [gateCNOT b c hbc] ++ [gateCNOT a c hac]

lemma cczCircuit_size {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cczCircuit a b c hab hac hbc).size = 35 := by
  simp [cczCircuit, Circuit.size]

lemma act_ccz_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Qubits n) :
    act (cczCircuit a b c hab hac hbc).unitary (ket z) =
      (if z a && z b && z c then (-1 : ℂ) else 1) • ket z := by
  unfold cczCircuit
  simp only [circuit_unitary_append, act_mul, act_vsmul, act_gateT_ket, act_gateT_pow_ket, act_cnot_ket,
    smul_smul, Function.update_self, Function.update_of_ne hab, Function.update_of_ne hac,
    Function.update_of_ne hbc, Function.update_of_ne hbc.symm, Function.update_idem]
  have hxa : ∀ x y : Bool, xor (xor x y) y = x := by intro x y; cases x <;> cases y <;> rfl
  simp only [hxa]
  have hupd_b : Function.update z b (z b) = z := Function.update_eq_self b z
  have hupd_c : Function.update z c (z c) = z := Function.update_eq_self c z
  rw [hupd_b, hupd_c]
  congr 1
  cases z a <;> cases z b <;> cases z c <;> simp only [Bool.false_and, Bool.true_and,
    Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true, mul_one, one_mul]
  all_goals
    ring_nf
    rw [← Complex.exp_nat_mul]
    push_cast
    try (rw [show (16 : ℂ) * (Complex.I * ↑Real.pi * (1 / 4)) = (2 : ℕ) * (2 * ↑Real.pi * Complex.I) by
      push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow])
    try (rw [show (4 : ℂ) * (Complex.I * ↑Real.pi * (1 / 4)) = ↑Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I])

noncomputable def toffoliCircuit {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit CliffordT n :=
  [gateH c] ++ cczCircuit a b c hab hac hbc ++ [gateH c]

lemma toffoliCircuit_size {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (toffoliCircuit a b c hab hac hbc).size = 37 := by
  have h := cczCircuit_size a b c hab hac hbc
  simp only [toffoliCircuit, Circuit.size, List.length_append, List.length_cons, List.length_nil] at h ⊢
  omega

lemma act_toffoli_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (z : Qubits n) :
    act (toffoliCircuit a b c hab hac hbc).unitary (ket z) =
      ket (Function.update z c (xor (z c) (z a && z b))) := by
  unfold toffoliCircuit
  simp only [circuit_unitary_append, act_mul, act_gateH_ket, act_vsmul, act_vadd, act_ccz_ket,
    Function.update_self, Function.update_of_ne hac, Function.update_of_ne hbc,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_smul, Function.update_idem]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    norm_cast; rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  cases hza : z a <;> cases hzb : z b <;> cases hzc : z c <;>
  · ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true]
    try (linear_combination (ket (Function.update z c false) y * 2) * hsq)
    try (linear_combination (ket (Function.update z c true) y * 2) * hsq)


end Lemma13Helper

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open scoped ComplexConjugate
namespace PrepareVector
noncomputable section
def splitBits (r b : ℕ) : Qubits (r+b) ≃ Qubits r × Qubits b where
  toFun z := (fun i => z (Fin.castAdd b i),fun i => z (Fin.natAdd r i))
  invFun x := Fin.append x.1 x.2
  left_inv := by
    intro z
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  right_inv := by
    intro x
    rcases x with ⟨x,y⟩
    simp

@[simp] theorem splitBits_symm (r b : ℕ) (x : Qubits r) (y : Qubits b) :
    (splitBits r b).symm (x,y)=Fin.append x y := rfl

theorem sum_split {A : Type*} [AddCommMonoid A] {r b : ℕ} (f : Qubits (r+b) → A) :
    ∑ z, f z = ∑ x : Qubits r, ∑ y : Qubits b, f (Fin.append x y) := by
  rw [← Equiv.sum_comp (splitBits r b).symm f]
  simp [Fintype.sum_prod_type]

@[simp] theorem kTensor_apply {r b k : ℕ} (g : EuclideanSpace ℂ (Qubits b)) (x : Qubits r) (y : Qubits b) :
    kTensor r k g (Fin.append x y) = (if x=natToBits r k then 1 else 0)*g y := by
  simp [kTensor]

@[simp] theorem padZero_apply {r b : ℕ} (g : EuclideanSpace ℂ (Qubits r)) (x : Qubits r) (y : Qubits b) :
    padZero b g (Fin.append x y) = g x*(if y=(fun _ : Fin b => false) then 1 else 0) := by
  have h : (∀ i : Fin b, y i=false) ↔ y=(fun _ : Fin b => false) := by
    constructor
    · intro h; funext i; exact h i
    · intro h; rw [h]; simp
  simp [padZero,h]

theorem padZero_norm {r : ℕ} (b : ℕ) (g : EuclideanSpace ℂ (Qubits r)) :
    ‖padZero b g‖=‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,sum_split]
  simp only [padZero_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (fun _ : Fin b => false)]
  · simp
  · intro y _ hy; simp [hy]
  · simp

theorem projZero_norm {r a : ℕ} (g : EuclideanSpace ℂ (Qubits (r+a))) : ‖projZero g‖ ≤ ‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,sum_split]
  apply Finset.sum_le_sum
  intro x _
  change ‖g (Fin.append x (fun _ : Fin a => false))‖^2 ≤ _
  exact Finset.single_le_sum (f:=fun y : Qubits a => ‖g (Fin.append x y)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem inner_kTensor {r b k l : ℕ} (g h : EuclideanSpace ℂ (Qubits b)) :
    inner ℂ (kTensor r k g) (kTensor r l h) =
      if natToBits r k=natToBits r l then inner ℂ g h else 0 := by
  rw [PiLp.inner_apply, sum_split]
  simp only [kTensor_apply]
  by_cases he : natToBits r k=natToBits r l
  · rw [if_pos he]
    simp only [he]
    rw [Finset.sum_eq_single (natToBits r l)]
    · simp [PiLp.inner_apply]
    · intro x _ hx; simp [hx]
    · simp
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro x _
    by_cases h₁ : x=natToBits r k
    · have h₂ : x≠natToBits r l := fun h₂ => he (h₁.symm.trans h₂)
      simp [h₁,h₂,he]
    · simp [h₁]

theorem kTensor_orthonormal {r b K : ℕ} (hk : K<2^r) (g : Fin (K+1) → EuclideanSpace ℂ (Qubits b))
    (hg : ∀ k, ‖g k‖=1) : Orthonormal ℂ (fun k : Fin (K+1) => kTensor r k.val (g k)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [inner_kTensor]
  by_cases he : i=j
  · subst j
    simp [hg,inner_self_eq_norm_sq_to_K]
  · have hneq : natToBits r i.val≠natToBits r j.val := by
      intro hh
      have h := congrArg (bitsEquivFin r) hh
      simp only [natToBits,Equiv.apply_symm_apply,Fin.mk.injEq] at h
      have hi : i.val<2^r := (Nat.le_of_lt_succ i.isLt).trans_lt hk
      have hj : j.val<2^r := (Nat.le_of_lt_succ j.isLt).trans_lt hk
      rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h
      exact he (Fin.ext h)
    simp [hneq,he]

theorem weighted_norm_sq {r b K : ℕ} (hk : K<2^r) (g : Fin (K+1) → EuclideanSpace ℂ (Qubits b))
    (hg : ∀ k, ‖g k‖=1) (w : Fin (K+1) → ℂ) :
    ‖∑ k : Fin (K+1), w k • kTensor r k.val (g k)‖^2=∑ k, ‖w k‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ]
  rw [(kTensor_orthonormal hk g hg).inner_sum w w Finset.univ]
  simp [Complex.mul_conj, Complex.sq_norm, Complex.normSq_apply]

theorem lambda_pos (K : ℕ) : 0<lambdaK K := by
  unfold lambdaK
  have hsum : (1:ℝ) ≤ ∑ k ∈ Finset.range (K+1), Real.pi^k/(k.factorial:ℝ) := by
    have h := Finset.single_le_sum (f:=fun k : ℕ => Real.pi^k/(k.factorial:ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : 0<K+1))
    simpa using h
  linarith
theorem alpha_nonneg (K k : ℕ) : 0 ≤ alphaK K k := by
  unfold alphaK
  have := lambda_pos K
  positivity
theorem alpha_sum (K : ℕ) : (∑ k : Fin (K+1), alphaK K k)=1 := by
  unfold alphaK
  have hlambda := lambda_pos K
  simp_rw [show ∀ k : Fin (K+1), Real.pi^k.val/(lambdaK K*(k.val.factorial:ℝ)) =
        (Real.pi^k.val/(k.val.factorial:ℝ))/lambdaK K by intro k; ring]
  rw [←Finset.sum_div]
  change (∑ k : Fin (K+1), (fun i : ℕ => Real.pi^i/(i.factorial:ℝ)) k.val)/lambdaK K=1
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.pi^i/(i.factorial:ℝ))]
  change lambdaK K/lambdaK K=1
  exact div_self hlambda.ne'
theorem taylor_norm {K b : ℕ} (g : Fin (K+1) → EuclideanSpace ℂ (Qubits b)) (hg : ∀ k, ‖g k‖=1) :
    ‖∑ k : Fin (K+1), (Real.sqrt (alphaK K k):ℂ) • kTensor (kWidth K) k (g k)‖=1 := by
  have hk : K<2^kWidth K := by
    have := Nat.le_pow_clog (by decide : 1<2) (K+1)
    unfold kWidth
    omega
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [weighted_norm_sq hk g hg]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (alpha_nonneg _ _)]
  rw [alpha_sum]
  norm_num
end
end PrepareVector

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector Lemma13Helper
namespace PrepareTensor
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def tensorBits {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    EuclideanSpace ℂ (Qubits (r+b)) :=
  WithLp.toLp 2 fun z => u (fun i => z (Fin.castAdd b i))*v (fun i => z (Fin.natAdd r i))

@[simp] theorem tensor_apply {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b))
    (x : Qubits r) (y : Qubits b) : tensorBits u v (Fin.append x y)=u x*v y := by
  simp [tensorBits]

theorem tensor_norm {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    ‖tensorBits u v‖=‖u‖*‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,sum_split]
  simp only [tensor_apply,norm_mul,mul_pow]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

theorem tensor_ket {r b : ℕ} (x : Qubits r) (y : Qubits b) :
    tensorBits (ket x) (ket y)=ket (Fin.append x y) := by
  ext z
  let p := splitBits r b z
  have h : Fin.append p.1 p.2=z := (splitBits r b).symm_apply_apply z
  rw [←h,tensor_apply]
  simp only [ket,PiLp.single_apply]
  have he : Fin.append p.1 p.2=Fin.append x y ↔ p.1=x ∧ p.2=y := by
    constructor
    · intro hh
      have hh' : (p.1,p.2)=(x,y) := (splitBits r b).symm.injective (show (splitBits r b).symm (p.1,p.2)=(splitBits r b).symm (x,y) from hh)
      simpa only [Prod.mk.injEq] using hh'
    · rintro ⟨rfl,rfl⟩; rfl
  rw [if_congr he rfl rfl]
  by_cases h₁ : p.1=x <;> by_cases h₂ : p.2=y <;> simp [h₁,h₂]

def leftEmb (r b : ℕ) : Fin r ↪ Fin (r+b) :=
  ⟨Fin.castAdd b,fun _ _ h => Fin.ext (congrArg (fun i : Fin (r+b) => i.val) h)⟩
def rightEmb (r b : ℕ) : Fin b ↪ Fin (r+b) :=
  ⟨Fin.natAdd r,fun _ _ h => Fin.ext (by have hh := congrArg (fun i : Fin (r+b) => i.val) h; simp at hh; exact hh)⟩

theorem left_range (r b : ℕ) (i : Fin (r+b)) :
    i∈Set.range (leftEmb r b) ↔ i.val < r := by
  constructor
  · rintro ⟨j,rfl⟩; exact j.isLt
  · intro h; exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
theorem right_range (r b : ℕ) (i : Fin (r+b)) :
    i∈Set.range (rightEmb r b) ↔ r  ≤  i.val := by
  constructor
  · rintro ⟨j,rfl⟩; change r  ≤  r+j.val; omega
  · intro h
    exact ⟨⟨i.val-r,by have := i.isLt; omega⟩,Fin.ext (by change r+(i.val-r)=i.val; omega)⟩

theorem embed_left_entry {r b : ℕ} (A : Matrix (Qubits r) (Qubits r) ℂ)
    (x x' : Qubits r) (y y' : Qubits b) :
    embedOp A (leftEmb r b) (Fin.append x y) (Fin.append x' y') =
      if y=y' then A x x' else 0 := by
  have he : (∀ a : Fin (r+b), a∉Set.range (leftEmb r b) → Fin.append x y a=Fin.append x' y' a) ↔ y=y' := by
    constructor
    · intro h; funext i
      have hh : Fin.natAdd r i∉Set.range (leftEmb r b) := by rw [left_range]; simp
      simpa using h (Fin.natAdd r i) hh
    · intro h; subst y'
      intro a ha
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a ha
      · intro hi
        exfalso; apply hi; rw [left_range]; exact i.isLt
      · intro; simp
  unfold embedOp
  simp only [Matrix.of_apply]
  rw [if_congr he rfl rfl]
  have hl (v : Qubits r) (z : Qubits b) :
    Fin.append v z ∘ leftEmb r b=v := by
    funext i; change Fin.append v z (Fin.castAdd b i)=v i; simp
  rw [hl,hl]

theorem embed_right_entry {r b : ℕ} (A : Matrix (Qubits b) (Qubits b) ℂ)
    (x x' : Qubits r) (y y' : Qubits b) :
    embedOp A (rightEmb r b) (Fin.append x y) (Fin.append x' y') =
      if x=x' then A y y' else 0 := by
  have he : (∀ a : Fin (r+b), a∉Set.range (rightEmb r b) → Fin.append x y a=Fin.append x' y' a) ↔ x=x' := by
    constructor
    · intro h; funext i
      have hh : Fin.castAdd b i∉Set.range (rightEmb r b) := by rw [right_range]; change ¬r  ≤  i.val; omega
      simpa using h (Fin.castAdd b i) hh
    · intro h; subst x'
      intro a ha
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a ha
      · intro; simp
      · intro hi; exfalso; apply hi; rw [right_range]; change r  ≤  r+i.val; omega
  unfold embedOp
  simp only [Matrix.of_apply]
  rw [if_congr he rfl rfl]
  have hl (v : Qubits r) (z : Qubits b) :
    Fin.append v z ∘ rightEmb r b=z := by
    funext i; change Fin.append v z (Fin.natAdd r i)=z i; simp
  rw [hl,hl]

theorem act_left {r b : ℕ} (A : Matrix (Qubits r) (Qubits r) ℂ)
    (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    act (embedOp A (leftEmb r b)) (tensorBits u v)=tensorBits (act A u) v := by
  ext z
  let p := splitBits r b z
  have h : Fin.append p.1 p.2=z := (splitBits r b).symm_apply_apply z
  rw [←h,tensor_apply]
  simp only [act,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct]
  rw [sum_split]
  simp_rw [embed_left_entry,tensor_apply]
  have he (x : Qubits r) : (∑ y : Qubits b, (if p.2=y then A p.1 x else 0)*(u x*v y)) = A p.1 x*(u x*v p.2) := by
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  simp_rw [he,←mul_assoc]
  rw [Finset.sum_mul]

theorem act_right {r b : ℕ} (A : Matrix (Qubits b) (Qubits b) ℂ)
    (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    act (embedOp A (rightEmb r b)) (tensorBits u v)=tensorBits u (act A v) := by
  ext z
  let p := splitBits r b z
  have h : Fin.append p.1 p.2=z := (splitBits r b).symm_apply_apply z
  rw [←h,tensor_apply]
  simp only [act,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct]
  rw [sum_split]
  simp_rw [embed_right_entry,tensor_apply]
  rw [Finset.sum_eq_single p.1]
  · simp only [if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  · intro x _ hx; simp [Ne.symm hx]
  · simp

theorem tensor_padZero {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) :
    tensorBits u (zeroKet b)=padZero b u := by
  ext z
  let p := splitBits r b z
  have h : Fin.append p.1 p.2=z := (splitBits r b).symm_apply_apply z
  rw [←h,tensor_apply,padZero_apply]
  simp [zeroKet,ket,PiLp.single_apply]

theorem tensor_smul_left {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) (c : ℂ) :
    tensorBits (c•u) v=c•tensorBits u v := by ext z; simp [tensorBits,mul_assoc]
theorem tensor_smul_right {r b : ℕ} (u : EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) (c : ℂ) :
    tensorBits u (c•v)=c•tensorBits u v := by ext z; simp [tensorBits]; ring
theorem tensor_sum_left {r b : ℕ} {I : Type*} [Fintype I] (u : I→EuclideanSpace ℂ (Qubits r)) (v : EuclideanSpace ℂ (Qubits b)) :
    tensorBits (∑ i,u i) v=∑ i,tensorBits (u i) v := by
  ext z; simp [tensorBits,Finset.sum_mul]
theorem tensor_sum_right {r b : ℕ} {I : Type*} [Fintype I] (u : EuclideanSpace ℂ (Qubits r)) (v : I→EuclideanSpace ℂ (Qubits b)) :
    tensorBits u (∑ i,v i)=∑ i,tensorBits u (v i) := by
  ext z; simp [tensorBits,Finset.mul_sum]
end
end PrepareTensor

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open Lemma13Helper PrepareVector PrepareTensor
namespace PrepareUniform
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
def scale : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

def uniformOn {N : ℕ} (L : List (Fin N)) : EuclideanSpace ℂ (Qubits N) :=
  WithLp.toLp 2 fun x => if ∀ i : Fin N, i∉L → x i=false then scale^L.length else 0

theorem gateH_entry {N : ℕ} (w : Fin N) (y z : Qubits N) :
    Circuit.unitary [gateH w] y z =
      if ∀ i : Fin N, i≠w → y i=z i then hadamard (y w) (z w) else 0 := by
  simp only [Circuit.unitary,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.prod_cons,List.prod_nil,mul_one,gateH,embedOp,Matrix.of_apply]
  have hr : Set.range (emb1 w)={w} := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩; rfl
    · intro h; have : i = w := h; subst i; exact ⟨0,rfl⟩
  have he : (∀ a ∉ Set.range (emb1 w), y a = z a) ↔ (∀ i : Fin N, i ≠ w → y i = z i) := by rw [hr]; simp
  change (if ∀ a ∉ Set.range (emb1 w), y a = z a then hadamard (y w) (z w) else 0) = _
  simp only [he]

theorem gateH_apply {N : ℕ} (w : Fin N) (v : EuclideanSpace ℂ (Qubits N)) (y : Qubits N) :
    act (Circuit.unitary [gateH w]) v y =
      scale * (v (Function.update y w false) + (if y w then -1 else 1)*v (Function.update y w true)) := by
  classical
  let f (b : Bool) := Function.update y w b
  have hinj : Function.Injective f := by intro a b h; have := congrFun h w; simpa [f] using this
  change (∑ z : Qubits N, Circuit.unitary [gateH w] y z * v z)=_
  simp_rw [gateH_entry]
  rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hinj h),Fintype.sum_bool]
    have hgood (b : Bool) : ∀ i : Fin N, i≠w → y i=f b i := by intro i hi; simp [f,Function.update_of_ne hi]
    rw [if_pos (hgood false),if_pos (hgood true)]
    simp [f,hadamard,scale]
    cases h : y w <;> simp [h] <;> ring
  · intro z _ hz
    have hnot : ¬∀ i : Fin N, i≠w → y i=z i := by
      intro h
      apply hz
      apply Finset.mem_image.mpr
      refine ⟨z w,Finset.mem_univ _,?_⟩
      funext i
      by_cases hi : i=w
      · subst i; simp [f]
      · simp [f,Function.update_of_ne hi,h i hi]
    rw [if_neg hnot,zero_mul]

theorem uniform_nil (N : ℕ) : uniformOn ([] : List (Fin N))=zeroKet N := by
  ext x
  have he : (∀ i : Fin N, i ∉ ([] : List (Fin N)) → x i=false) ↔ x=(fun _ : Fin N=>false) := by
    simp only [List.not_mem_nil,not_false_eq_true,true_implies]
    constructor
    · intro h; funext i; exact h i
    · intro h; rw [h]; simp
  change (if (∀ i : Fin N, i ∉ ([] : List (Fin N)) → x i=false) then scale^0 else 0) = _
  simp [zeroKet,ket,PiLp.single_apply,funext_iff]

theorem uniform_step {N : ℕ} (L : List (Fin N)) (w : Fin N) (hw : w∉L) :
    act (Circuit.unitary [gateH w]) (uniformOn L)=uniformOn (w::L) := by
  ext y
  rw [gateH_apply]
  have htrue : ¬∀ i : Fin N, i∉L → Function.update y w true i=false := by
    intro h
    have := h w hw
    simp at this
  have hfalse : (∀ i : Fin N, i∉L → Function.update y w false i=false) ↔
      (∀ i : Fin N, i∉w::L → y i=false) := by
    constructor
    · intro h i hi
      have hwi : i≠w := fun he => hi (by simp [he])
      have hLi : i∉L := fun hm => hi (by simp [hm])
      simpa [Function.update_of_ne hwi] using h i hLi
    · intro h i hi
      by_cases he : i=w
      · subst i; simp
      · rw [Function.update_of_ne he]
        exact h i (by simp [he,hi])
  simp only [uniformOn,WithLp.ofLp_toLp,htrue,if_false,mul_zero,add_zero,List.length_cons]
  split_ifs with h₁ h₂ h₂
  · rw [pow_succ']
  · exact False.elim (h₂ (hfalse.mp h₁))
  · exact False.elim (h₁ (hfalse.mpr h₂))
  · simp

def uniformCircuit {N : ℕ} (L : List (Fin N)) : Circuit CliffordT N := L.reverse.map gateH

theorem uniformCircuit_size {N : ℕ} (L : List (Fin N)) : (uniformCircuit L).size=L.length := by simp [uniformCircuit,Circuit.size]
theorem uniformCircuit_action {N : ℕ} (L : List (Fin N)) (hL : L.Nodup) :
    act (uniformCircuit L).unitary (zeroKet N)=uniformOn L := by
  induction L with
  | nil => rw [uniform_nil]; simp [uniformCircuit,Circuit.unitary,act_one]
  | cons w L ih =>
    obtain ⟨hw,hL'⟩ := List.nodup_cons.mp hL
    have he : uniformCircuit (w::L)=uniformCircuit L++[gateH w] := by simp [uniformCircuit]
    rw [he,circuit_unitary_append,act_mul,ih hL',uniform_step L w hw]

theorem uniform_all (N : ℕ) : uniformOn (List.finRange N)=plusM N := by
  ext x
  simp [uniformOn,plusM,scale,List.mem_finRange]
theorem uniform_full (N : ℕ) :
    ∃ H : Circuit CliffordT N, H.size=N ∧ act H.unitary (zeroKet N)=plusM N := by
  refine ⟨uniformCircuit (List.finRange N),by simp [uniformCircuit_size],?_⟩
  rw [uniformCircuit_action _ (List.nodup_finRange _),uniform_all]

theorem plusM_norm (N : ℕ) : ‖plusM N‖=1 := by
  obtain ⟨H,_,hH⟩ := uniform_full N
  rw [←hH,act_norm_of_mem_unitaryGroup (cliffordT_circuit_unitary H) _]
  simp [zeroKet,ket]
end
end PrepareUniform

theorem normalize_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v ψ : E) (p e : ℝ) (hψ : ‖ψ‖=1) (hp : 0<p) (he : 0 ≤ e) (hsmall : e<p)
    (h : ‖v-p•ψ‖ ≤ e) :
    0<‖v‖ ∧ ‖(‖v‖⁻¹)•v-ψ‖ ≤ 2*e/p := by
  have hnorm : ‖p•ψ‖=p := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hψ,mul_one]
  have hdist : |‖v‖-p| ≤ e := by
    have hh := abs_norm_sub_norm_le v (p•ψ)
    rw [hnorm] at hh
    exact hh.trans h
  have hv : 0<‖v‖ := by
    have hh := (abs_le.mp hdist).1
    linarith
  refine ⟨hv,?_⟩
  have ha : ‖(‖v‖⁻¹)•v-p⁻¹•v‖ = |‖v‖-p|/p := by
    rw [←sub_smul,norm_smul,Real.norm_eq_abs]
    have h' : ‖v‖⁻¹-p⁻¹=(p-‖v‖)/(‖v‖*p) := by field_simp <;> ring
    rw [h',abs_div,abs_of_pos (mul_pos hv hp),abs_sub_comm]
    field_simp
  have hb : ‖p⁻¹•v-ψ‖  ≤  e/p := by
    have hh : p⁻¹•(v-p•ψ)=p⁻¹•v-ψ := by
      rw [smul_sub,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
    rw [←hh,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)).trans_eq (by ring)
  calc
    _  ≤  ‖(‖v‖⁻¹)•v-p⁻¹•v‖+‖p⁻¹•v-ψ‖ := by
      rw [show (‖v‖⁻¹) • v - ψ = ((‖v‖⁻¹) • v - p⁻¹ • v) + (p⁻¹ • v - ψ) by abel]
      exact norm_add_le _ _
    _  ≤  e/p+e/p := add_le_add (by rw [ha]; exact div_le_div_of_nonneg_right hdist hp.le) hb
    _ = _ := by ring

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper
namespace PrepareFiber
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 4000000

def fiberState {r : ℕ} (P : Qubits r → Prop) [DecidablePred P] :
    EuclideanSpace ℂ (Qubits r) :=
  WithLp.toLp 2 fun x => if P x then scale^r else 0

theorem scale_norm_sq : ‖scale‖^2 = (1:ℝ)/2 := by
  simp [scale, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem fiber_norm_sq {r : ℕ} (P : Qubits r → Prop) [DecidablePred P] :
    ‖fiberState P‖^2 = ((Finset.univ.filter P).card : ℝ)/2^r := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [fiberState, WithLp.ofLp_toLp]
  have h (x : Qubits r) : ‖(if P x then scale^r else 0)‖^2 =
      if P x then ((1:ℝ)/2)^r else 0 := by
    split_ifs
    · rw [norm_pow, ←pow_mul, Nat.mul_comm, pow_mul, scale_norm_sq]
    · simp
  simp_rw [h]
  rw [←Finset.sum_filter]
  simp [div_pow, div_eq_mul_inv]

theorem fiber_decompose {r b K : ℕ} (f : Qubits r → Option (Fin (K+1)))
    (hK : K < 2^b) (pos : ∀ k : Fin (K+1), 0 < (Finset.univ.filter (fun x => f x=some k)).card) :
    ∃ g : Fin (K+1) → EuclideanSpace ℂ (Qubits r), (∀ k, ‖g k‖=1) ∧
      (∑ k : Fin (K+1), kTensor b k (fiberState (fun x => f x=some k))) =
      ∑ k : Fin (K+1),
        (Real.sqrt (((Finset.univ.filter (fun x => f x=some k)).card:ℝ)/2^r):ℂ) • kTensor b k (g k) := by
  classical
  let v (k : Fin (K+1)) := fiberState (fun x => f x=some k)
  have hn (k : Fin (K+1)) : ‖v k‖ = Real.sqrt (((Finset.univ.filter (fun x => f x=some k)).card:ℝ)/2^r) := by
    rw [←fiber_norm_sq]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hp (k : Fin (K+1)) : 0<‖v k‖ := by rw [hn]; exact Real.sqrt_pos.2 (div_pos (by exact_mod_cast pos k) (by positivity))
  let g (k : Fin (K+1)) := ((‖v k‖:ℂ)⁻¹) • v k
  refine ⟨g,?_,?_⟩
  · intro k
    simp [g,norm_smul,abs_of_nonneg (norm_nonneg (v k)), (hp k).ne']
  · apply Finset.sum_congr rfl
    intro k _
    rw [←hn]
    ext z
    let p := splitBits b r z
    have hz : Fin.append p.1 p.2=z := (splitBits b r).symm_apply_apply z
    rw [←hz]
    simp only [kTensor_apply, g, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hm : (‖v k‖ : ℂ) ≠ 0 := by exact_mod_cast (hp k).ne'
    field_simp
    rfl
end
end PrepareFiber

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper
namespace PrepareRelabel
noncomputable section
set_option maxHeartbeats 4000000

def relabelVec {n m : ℕ} (e : Fin n ≃ Fin m) (v : EuclideanSpace ℂ (Qubits n)) :
    EuclideanSpace ℂ (Qubits m) := WithLp.toLp 2 fun z => v (z ∘ e)

def relabelBits {n m : ℕ} (e : Fin n ≃ Fin m) (x : Qubits n) : Qubits m :=
  x ∘ e.symm

theorem relabel_ket {n m : ℕ} (e : Fin n ≃ Fin m) (z : Qubits n) :
    relabelVec e (ket z) = ket (relabelBits e z) := by
  ext x
  simp only [relabelVec,relabelBits,WithLp.ofLp_toLp,ket,PiLp.single_apply]
  have h : x ∘ e = z ↔ x = z ∘ e.symm := by
    constructor
    · intro h; funext i
      have hh := congrFun h (e.symm i)
      simpa using hh
    · intro h; rw [h]; funext i; simp
  simp only [h]

theorem relabel_act {n m : ℕ} (e : Fin n ≃ Fin m) (A : Matrix (Qubits n) (Qubits n) ℂ)
    (v : EuclideanSpace ℂ (Qubits n)) :
    act (embedOp A e.toEmbedding) (relabelVec e v) = relabelVec e (act A v) := by
  ext y
  change (∑ z : Qubits m, embedOp A e.toEmbedding y z * v (z ∘ e)) = ∑ z : Qubits n, A (y ∘ e) z * v z
  have h (z : Qubits m) : embedOp A e.toEmbedding y z = A (y ∘ e) (z ∘ e) := by
    unfold embedOp
    simp
  simp_rw [h]
  let E : Qubits m ≃ Qubits n :=
    { toFun := fun z => z ∘ e
      invFun := fun z => z ∘ e.symm
      left_inv := by intro z; funext i; simp
      right_inv := by intro z; funext i; simp }
  exact Equiv.sum_comp E (fun z => A (y ∘ e) z * v z)

theorem relabel_zero {n m : ℕ} (e : Fin n ≃ Fin m) :
    relabelVec e (zeroKet n) = zeroKet m := by
  rw [zeroKet,relabel_ket]
  rfl

theorem relabel_circuit {n m : ℕ} (e : Fin n ≃ Fin m) (U : Circuit CliffordT n) :
    act (embedCircuit e.toEmbedding U).unitary (zeroKet m) =
      relabelVec e (act U.unitary (zeroKet n)) := by
  rw [←relabel_zero e,embedCircuit_unitary,relabel_act]

theorem ket_sum {r : ℕ} :
    plusM r = scale^r • ∑ x : Qubits r, ket x := by
  ext y
  simp [plusM,scale,ket,PiLp.single_apply]

theorem initial_uniform (r b : ℕ) :
    ∃ H : Circuit CliffordT (r+b), H.size=r ∧
      act H.unitary (zeroKet (r+b)) =
        scale^r • ∑ x : Qubits r, ket (Fin.append x (fun _ : Fin b => false)) := by
  obtain ⟨U,hs,hu⟩ := uniform_full r
  refine ⟨embedCircuit (leftEmb r b) U,by rw [embedCircuit_size,hs],?_⟩
  have hz : zeroKet (r+b)=tensorBits (zeroKet r) (zeroKet b) := by
    rw [zeroKet,zeroKet,zeroKet,tensor_ket]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [hz,embedCircuit_unitary,act_left,hu]
  ext z
  let p := splitBits r b z
  have hp : Fin.append p.1 p.2=z := (splitBits r b).symm_apply_apply z
  rw [←hp,tensor_apply]
  simp only [plusM,zeroKet,ket,PiLp.single_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,WithLp.ofLp_toLp,WithLp.ofLp_sum]
  have he (x : Qubits r) : Fin.append p.1 p.2 = Fin.append x (fun _ : Fin b => false) ↔ p.1=x ∧ p.2=(fun _ : Fin b => false) := by
    constructor
    · intro h
      have := (splitBits r b).symm.injective (show (splitBits r b).symm (p.1,p.2) = (splitBits r b).symm (x,fun _ => false) from h)
      simpa only [Prod.mk.injEq] using this
    · rintro ⟨h₁,h₂⟩; rw [h₁,h₂]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.single_apply,he]
  by_cases h : p.2=(fun _ : Fin b => false) <;> simp [h,scale]
end
end PrepareRelabel

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open PrepareVector PrepareTensor PrepareUniform Lemma13Helper PrepareRelabel PrepareFiber
namespace PrepareSamplerQuantum
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def samplerWire (r b s : ℕ) : Fin ((r+(1+b))+s) ↪ Fin ((b+r)+(s+1)) :=
  ⟨fun i => ⟨if i.val<r then b+i.val else if i.val=r then b+r+s else
      if i.val<r+1+b then i.val-r-1 else i.val-1,by
        split_ifs <;> have := i.isLt <;> omega⟩,
    by intro i j h
       have hh := congrArg Fin.val h
       dsimp at hh
       apply Fin.ext
       split_ifs at hh <;> have := i.isLt <;> have := j.isLt <;> omega⟩

theorem samplerWire_val (r b s : ℕ) (i : Fin ((r+(1+b))+s)) :
    (samplerWire r b s i).val = if i.val<r then b+i.val else if i.val=r then b+r+s else
      if i.val<r+1+b then i.val-r-1 else i.val-1 := rfl

def samplerPerm (r b s : ℕ) : Fin ((r+(1+b))+s) ≃ Fin ((b+r)+(s+1)) :=
  Equiv.ofBijective (samplerWire r b s) ⟨(samplerWire r b s).injective,
    (Finite.injective_iff_surjective_of_equiv (finCongr (by omega : (r+(1+b))+s=(b+r)+(s+1)))).mp (samplerWire r b s).injective⟩

def outBits {r b s : ℕ} (x : Qubits r) (y : Qubits (1+b)) :
    Qubits ((b+r)+(s+1)) :=
  Fin.append (Fin.append (fun i : Fin b => y (Fin.natAdd 1 i)) x)
    (Fin.append (fun _ : Fin s => false) (fun _ : Fin 1 => y 0))

theorem samplerPerm_bits {r b s : ℕ} (x : Qubits r) (y : Qubits (1+b)) :
    relabelBits (samplerPerm r b s) (Fin.append (Fin.append x y) (fun _ : Fin s => false)) =
      outBits (s:=s) x y := by
  funext j
  obtain ⟨i,rfl⟩ := (samplerPerm r b s).surjective j
  change relabelBits (samplerPerm r b s) _ ((samplerPerm r b s) i)=_
  simp only [relabelBits,Function.comp_apply,Equiv.symm_apply_apply]
  change _ = outBits (s:=s) x y (samplerWire r b s i)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · have he : samplerWire r b s (Fin.castAdd s (Fin.castAdd (1+b) a)) =
          Fin.castAdd (s+1) (Fin.natAdd b a) := by
        apply Fin.ext
        simp [samplerWire_val, show a.val<r from a.isLt]
      rw [he]; simp [outBits]
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · have ha : a=0 := Subsingleton.elim _ _
        subst a
        have he : samplerWire r b s (Fin.castAdd s (Fin.natAdd r (Fin.castAdd b (0:Fin 1)))) =
            Fin.natAdd (b+r) (Fin.natAdd s (0:Fin 1)) := by
          apply Fin.ext
          simp [samplerWire_val]
        rw [he]; simp [outBits]; congr 1
      · have he : samplerWire r b s (Fin.castAdd s (Fin.natAdd r (Fin.natAdd 1 a))) =
            Fin.castAdd (s+1) (Fin.castAdd r a) := by
          apply Fin.ext
          simp [samplerWire_val, show r+1+a.val<r+1+b by omega]
          omega
        rw [he]; simp [outBits]
  · have he : samplerWire r b s (Fin.natAdd (r+(1+b)) j) =
        Fin.natAdd (b+r) (Fin.castAdd 1 j) := by
      apply Fin.ext
      simp [samplerWire_val]; split_ifs <;> omega
    rw [he]; simp [outBits]

theorem relabel_sum {n m : ℕ} (e : Fin n ≃ Fin m) {I : Type*} [Fintype I]
    (v : I → EuclideanSpace ℂ (Qubits n)) (a : ℂ) :
    relabelVec e (a • ∑ i, v i) = a • ∑ i, relabelVec e (v i) := by
  ext z; simp [relabelVec]

theorem coherent_output {r b s : ℕ} (f : Qubits r → Qubits (1+b))
    (U : Circuit CliffordT ((r+(1+b))+s))
    (hs : ∀ x : Qubits r,
       act U.unitary (inputState (Fin.append x (fun _ : Fin (1+b) => false)) s)
       = inputState (Fin.append x (f x)) s) :
    ∃ V : Circuit CliffordT ((b+r)+(s+1)), V.size  ≤  r+U.size ∧
      act V.unitary (zeroKet ((b+r)+(s+1))) =
      scale^r • ∑ x : Qubits r, ket (outBits (s:=s) x (f x)) := by
  let e := samplerPerm r b s
  obtain ⟨H,hsize,hH⟩ := initial_uniform r ((1+b)+s)
  let eqn : r+((1+b)+s)=(r+(1+b))+s := by omega
  let H' := embedCircuit (finCongr eqn).toEmbedding H
  have hH' : act H'.unitary (zeroKet ((r+(1+b))+s)) =
       scale^r • ∑ x : Qubits r, inputState (Fin.append x (fun _ : Fin (1+b) => false)) s := by
    rw [relabel_circuit,hH,relabel_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [relabel_ket]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · have he : (finCongr eqn).symm (Fin.castAdd s (Fin.castAdd (1+b) a)) =
            Fin.castAdd ((1+b)+s) a := Fin.ext rfl
        unfold relabelBits
        rw [Function.comp_apply,he]
        simp
      · have he : (finCongr eqn).symm (Fin.castAdd s (Fin.natAdd r a)) =
            Fin.natAdd r (Fin.castAdd s a) := Fin.ext rfl
        unfold relabelBits
        rw [Function.comp_apply,he]
        simp
    · have he : (finCongr eqn).symm (Fin.natAdd (r+(1+b)) j) =
          Fin.natAdd r (Fin.natAdd (1+b) j) := Fin.ext (by simp; omega)
      unfold relabelBits
      rw [Function.comp_apply,he]
      simp
  refine ⟨embedCircuit e.toEmbedding (H'++U),?_,?_⟩
  · simp [H',embedCircuit_size,circuit_size_append,hsize]
  · rw [relabel_circuit,circuit_unitary_append,act_mul,hH',act_vsmul,act_sum,relabel_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [hs x,inputState,relabel_ket,samplerPerm_bits]
def labelBits {b : ℕ} (y : Qubits (1+b)) : Qubits b :=
  fun i => y (Fin.natAdd 1 i)

def flagWire (r b s : ℕ) : Fin ((b+r)+(s+1)) :=
  Fin.natAdd (b+r) (Fin.natAdd s (0:Fin 1))

theorem flip_outBits {r b s : ℕ} (x : Qubits r) (y : Qubits (1+b)) :
    Function.update (outBits (s:=s) x y) (flagWire r b s) (!(outBits (s:=s) x y (flagWire r b s))) =
      Fin.append (Fin.append (labelBits y) x)
        (Fin.append (fun _ : Fin s => false) (fun _ : Fin 1 => !y 0)) := by
  funext i
  have hflag : outBits (s:=s) x y (flagWire r b s)=y 0 := by simp [outBits,flagWire]
  rw [hflag]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hn : Fin.castAdd (s+1) j ≠ flagWire r b s := by
      intro h
      have hh := congrArg Fin.val h
      simp [flagWire] at hh
      omega
    simp [Function.update_of_ne hn,outBits,labelBits]
    rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have hn : Fin.natAdd (b+r) (Fin.castAdd 1 j) ≠ flagWire r b s := by
        intro h
        have hh := congrArg Fin.val h
        simp [flagWire] at hh
        omega
      simp [Function.update_of_ne hn,outBits,labelBits]
    · have he : j=0 := Subsingleton.elim _ _
      subst j
      simp [flagWire,outBits]

theorem projection_of_output {r b s K : ℕ} (f : Qubits r → Qubits (1+b))
    (F : Qubits r → Option (Fin (K+1)))
    (hF : ∀ x k, F x=some k ↔ f x 0=true ∧ labelBits (f x)=natToBits b k)
    (hs : ∀ x, f x 0=true → ∃ k, F x=some k)
    (V : Circuit CliffordT ((b+r)+(s+1)))
    (hV : act V.unitary (zeroKet ((b+r)+(s+1))) =
      scale^r • ∑ x : Qubits r, ket (outBits (s:=s) x (f x))) :
    let W := V++gateXCircuit (flagWire r b s)
    projZero (act W.unitary (zeroKet ((b+r)+(s+1)))) =
      ∑ k : Fin (K+1), kTensor b k (fiberState (fun x => F x=some k)) := by
  classical
  dsimp only
  rw [circuit_unitary_append,act_mul,hV,act_vsmul,act_sum]
  simp_rw [act_gateX_ket,flip_outBits]
  ext z
  let p := splitBits b r z
  have hp : Fin.append p.1 p.2=z := (splitBits b r).symm_apply_apply z
  rw [←hp]
  simp only [projZero,WithLp.ofLp_toLp,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,WithLp.ofLp_sum,Finset.sum_apply,ket,PiLp.single_apply,kTensor_apply,fiberState]
  have happ (x : Qubits r) :
      Fin.append (Fin.append p.1 p.2) (fun _ : Fin (s+1) => false) =
      Fin.append (Fin.append (labelBits (f x)) x) (Fin.append (fun _ : Fin s => false) (fun _ : Fin 1 => !f x 0)) ↔
      p.1=labelBits (f x) ∧ p.2=x ∧ f x 0=true := by
    constructor
    · intro h
      have hh := (splitBits (b+r) (s+1)).symm.injective (show
        (splitBits (b+r) (s+1)).symm (Fin.append p.1 p.2,fun _ => false)=
        (splitBits (b+r) (s+1)).symm (Fin.append (labelBits (f x)) x,Fin.append (fun _ : Fin s => false) (fun _ : Fin 1 => !f x 0)) from h)
      have hh₁ := congrArg Prod.fst hh
      have hh₂ := congrArg Prod.snd hh
      have he := (splitBits b r).symm.injective (show (splitBits b r).symm (p.1,p.2)=(splitBits b r).symm (labelBits (f x),x) from hh₁)
      have hf := congrFun hh₂ (Fin.natAdd s (0:Fin 1))
      simp only [Fin.append_right] at hf
      have hf' : f x 0=true := by
        change false = !f x 0 at hf
        cases hfx : f x 0 <;> simp [hfx] at hf ⊢
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he,hf'⟩
    · rintro ⟨h₁,h₂,h₃⟩
      rw [h₁,h₂,h₃]
      congr 1
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  simp_rw [happ]
  have hsum : (∑ x : Qubits r, if p.1=labelBits (f x) ∧ p.2=x ∧ f x 0=true then (1:ℂ) else 0) =
      if p.1=labelBits (f p.2) ∧ f p.2 0=true then 1 else 0 := by
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro x _ hx
      simp [hx,Ne.symm hx]
    · simp
  rw [hsum]
  by_cases hex : ∃ k, F p.2=some k
  · obtain ⟨k,he⟩ := hex
    have hk := (hF p.2 k).mp he
    rw [Finset.sum_eq_single k]
    · simp [he,hk.1,hk.2]
    · intro j _ hj
      simp [he,hj,Ne.symm hj]
    · simp
  · have hf : f p.2 0=false := by
      cases h : f p.2 0
      · rfl
      · exact False.elim (hex (hs p.2 h))
    simp only [hf,Bool.false_eq_true,and_false,if_false,mul_zero]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro k _
    have hk : F p.2≠some k := fun h => hex ⟨k,h⟩
    simp [hk]

theorem coherent_sampler_generic {r b s K : ℕ} (f : Qubits r → Qubits (1+b))
    (F : Qubits r → Option (Fin (K+1)))
    (hK : K<2^b)
    (hF : ∀ x k, F x=some k ↔ f x 0=true ∧ labelBits (f x)=natToBits b k)
    (hs : ∀ x, f x 0=true → ∃ k, F x=some k)
    (pos : ∀ k : Fin (K+1), 0 < (Finset.univ.filter (fun x => F x=some k)).card)
    (U : Circuit CliffordT ((r+(1+b))+s))
    (hU : ∀ x : Qubits r,
       act U.unitary (inputState (Fin.append x (fun _ : Fin (1+b) => false)) s)
       = inputState (Fin.append x (f x)) s) :
    ∃ W : Circuit CliffordT ((b+r)+(s+1)), W.size ≤ r+U.size+6 ∧
      ∃ g : Fin (K+1) → EuclideanSpace ℂ (Qubits r), (∀ k, ‖g k‖=1) ∧
        projZero (act W.unitary (zeroKet ((b+r)+(s+1)))) =
        ∑ k : Fin (K+1), (Real.sqrt (((Finset.univ.filter (fun x => F x=some k)).card:ℝ)/2^r):ℂ) • kTensor b k (g k) := by
  obtain ⟨V,hVsize,hV⟩ := coherent_output f U hU
  obtain ⟨g,hg,hdecomp⟩ := fiber_decompose F hK pos
  refine ⟨V++gateXCircuit (flagWire r b s),?_,g,hg,?_⟩
  · rw [circuit_size_append,gateXCircuit_size]; omega
  · exact (projection_of_output f F hF hs V hV).trans hdecomp

end
end PrepareSamplerQuantum

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open AppendixModels PrepareSamplerQuantum
namespace PrepareTaylorBase
noncomputable section
set_option maxHeartbeats 5000000

theorem natToBits_bitsToNat {b : ℕ} (x : Qubits b) : natToBits b (bitsToNat x)=x := by
  unfold natToBits
  have he : (⟨bitsToNat x % 2^b,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^b)) = bitsEquivFin b x := by
    apply Fin.ext
    rw [←bitsEquivFin_apply]
    exact Nat.mod_eq_of_lt (bitsEquivFin b x).isLt
  rw [he,Equiv.symm_apply_apply]

theorem decode_iff (K : ℕ) (y : Qubits (1+Nat.clog 2 (K+1))) (k : Fin (K+1)) :
    sampleOutput K y=some k ↔ y 0=true ∧ labelBits y=natToBits (Nat.clog 2 (K+1)) k := by
  have hb : K<2^Nat.clog 2 (K+1) := by
    have := Nat.le_pow_clog (by decide : 1<2) (K+1)
    omega
  have hvalue : sampleValue K y=bitsToNat (labelBits y) := rfl
  constructor
  · intro h
    simp only [sampleOutput] at h
    split_ifs at h with hflag hv
    · have he := congrArg (fun z : Fin (K+1) => z.val) (Option.some.inj h)
      exact ⟨hflag,by rw [←he]; change labelBits y = natToBits (Nat.clog 2 (K+1)) (sampleValue K y); rw [hvalue,natToBits_bitsToNat]⟩
    all_goals contradiction
  · rintro ⟨hf,hl⟩
    have hv : sampleValue K y=k.val := by
      rw [hvalue,hl,←bitsEquivFin_apply]
      unfold natToBits
      rw [Equiv.apply_symm_apply]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [sampleOutput]
    rw [if_pos hf]
    have hlt : sampleValue K y<K+1 := by rw [hv]; exact k.isLt
    rw [dif_pos hlt]
    congr

theorem decode_exists (K : ℕ) (y : Qubits (1+Nat.clog 2 (K+1))) (hvalid : y 0=true → sampleValue K y ≤ K)
    (h : y 0=true) : ∃ k, sampleOutput K y=some k := by
  have hv := hvalid h
  refine ⟨⟨sampleValue K y,by omega⟩,?_⟩
  simp only [sampleOutput]
  rw [if_pos h,dif_pos (by omega : sampleValue K y<K+1)]

theorem taylor_base_from (K r : ℕ) (c : BoolCircuit r (1+kWidth K))
    (heta : (3/4:ℚ) ≤ samplerEta K)
    (hvalid : ∀ x : Qubits r, c.eval x 0=true → sampleValue K (c.eval x) ≤ K)
    (hlaw : ∀ k : Fin (K+1), (((Finset.univ.filter (fun x : Qubits r => sampleOutput K (c.eval x)=some k)).card:ℚ)/(2:ℚ)^r) =
       (samplerEta K/3)^4*(4:ℚ)^k.val/(k.val.factorial:ℚ))
    (U : Circuit CliffordT ((r+(1+kWidth K))+c.size))
    (hU : ∀ x : Qubits r, act U.unitary (inputState (Fin.append x (fun _ : Fin (1+kWidth K)=>false)) c.size)
        = inputState (Fin.append x (c.eval x)) c.size) :
    ∃ W : Circuit CliffordT ((kWidth K+r)+(c.size+1)), W.size ≤ r+U.size+6 ∧
      ∃ g : Fin (K+1) → EuclideanSpace ℂ (Qubits r), (∀ k, ‖g k‖=1) ∧
      projZero (act W.unitary (zeroKet ((kWidth K+r)+(c.size+1)))) =
        ∑ k : Fin (K+1), (Real.sqrt (((samplerEta K:ℝ)/3)^4*4^k.val/(k.val.factorial:ℝ)):ℂ) • kTensor (kWidth K) k (g k) := by
  let F (x : Qubits r) := sampleOutput K (c.eval x)
  have hk : K<2^kWidth K := by
    unfold kWidth
    have := Nat.le_pow_clog (by decide : 1<2) (K+1)
    omega
  have hprob (k : Fin (K+1)) : (((Finset.univ.filter (fun x : Qubits r => F x=some k)).card:ℝ)/2^r)
       = ((samplerEta K:ℝ)/3)^4*4^k.val/(k.val.factorial:ℝ) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) (hlaw k)
    push_cast at h
    exact h
  have he : 0<(samplerEta K:ℝ)/3 := by
    have hh : (3/4:ℝ) ≤ (samplerEta K:ℝ) := by
      have h := (Rat.cast_le (K:=ℝ)).mpr heta
      push_cast at h
      exact h
    linarith
  have hpos (k : Fin (K+1)) : 0<(Finset.univ.filter (fun x : Qubits r => F x=some k)).card := by
    have h : 0<(((Finset.univ.filter (fun x : Qubits r => F x=some k)).card:ℝ)/2^r) := by rw [hprob]; positivity
    by_contra! hn
    have hz : (Finset.univ.filter (fun x : Qubits r => F x=some k)).card=0 := by omega
    simp [hz] at h
  obtain ⟨W,hW,g,hg,h⟩ := coherent_sampler_generic c.eval F hk (fun x k => decode_iff K (c.eval x) k)
    (fun x hx => decode_exists K (c.eval x) (hvalid x) hx) hpos U hU
  exact ⟨W,hW,g,hg,by simpa only [hprob] using h⟩
end
end PrepareTaylorBase

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement AppendixModels PrepareTaylorBase

theorem taylor_base_assemble
    (four_factorial_sampler : ∃ C : ℕ, ∀ K : ℕ, 1  ≤  K →
      (3 / 4 : ℚ)  ≤  samplerEta K ∧
      ∃ (r : ℕ) (c : BoolCircuit r (1 + Nat.clog 2 (K + 1))),
        r  ≤  C * K * Nat.clog 2 (K + 1) ∧ c.size  ≤  C * K * Nat.clog 2 (K + 1) ∧
        (∀ x : Qubits r, c.eval x 0 = true → sampleValue K (c.eval x)  ≤  K) ∧
        ∀ k : Fin (K + 1), (((Finset.univ.filter (fun x : Qubits r => sampleOutput K (c.eval x) = some k)).card : ℚ) /
            (2 : ℚ) ^ r) = (samplerEta K/3)^4 * (4:ℚ)^k.val/(k.val.factorial:ℚ))
    (clean_boolean_compile : ∀ {n m : ℕ} (c : BoolCircuit n m),
       ∃ U : Circuit CliffordT ((n+m)+c.size), U.size  ≤  33*(6*c.size+m) ∧
       ∀ x : Qubits n, act U.unitary (inputState (Fin.append x (fun _ : Fin m => false)) c.size) =
          inputState (Fin.append x (c.eval x)) c.size) :
    ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K →
      ∃ (r a : ℕ) (W : Circuit CliffordT ((kWidth K+r)+a))
        (g : Fin (K+1) → EuclideanSpace ℂ (Qubits r)),
        r ≤ C*K*kWidth K ∧ a ≤ C*K*kWidth K ∧ W.size ≤ C*K*kWidth K ∧
        (∀ k, ‖g k‖=1) ∧
        projZero (act W.unitary (zeroKet ((kWidth K+r)+a))) =
          ∑ k : Fin (K+1), (Real.sqrt (((samplerEta K:ℝ)/3)^4*4^k.val/(k.val.factorial:ℝ)):ℂ) • kTensor (kWidth K) k (g k) := by
  obtain ⟨C,hC⟩ := four_factorial_sampler
  refine ⟨199*C+72,?_⟩
  intro K hK
  obtain ⟨heta,r,c,hr,hc,hvalid,hlaw⟩ := hC K hK
  obtain ⟨U,hsize,hU⟩ := clean_boolean_compile c
  obtain ⟨W,hW,g,hg,he⟩ := taylor_base_from K r c heta hvalid hlaw U hU
  have hwidth : 1 ≤ kWidth K := by
    unfold kWidth
    have hh := Nat.le_pow_clog (by decide : 1<2) (K+1)
    by_contra! hn
    have hz : Nat.clog 2 (K+1)=0 := by omega
    simp [hz] at hh
    omega
  change r ≤ C*K*kWidth K at hr
  change c.size ≤ C*K*kWidth K at hc
  change U.size ≤ 33*(6*c.size+(1+kWidth K)) at hsize
  have hw1 : kWidth K ≤ K*kWidth K := by simpa using Nat.mul_le_mul_right (kWidth K) hK
  have hprod : 1 ≤ K*kWidth K := Nat.mul_pos hK hwidth
  refine ⟨r,c.size+1,W,g,?_,?_,?_,hg,he⟩
  · have hcoef : C*K*kWidth K ≤ (199*C+72)*K*kWidth K := by
      gcongr <;> omega
    exact hr.trans hcoef
  · have hbound : (199*C+72)*K*kWidth K = 199*(C*K*kWidth K)+72*(K*kWidth K) := by ring
    rw [hbound]
    omega
  · have hsum : 33*(6*c.size+(1+kWidth K))  ≤  198*(C*K*kWidth K)+66*(K*kWidth K) := by
      nlinarith only [hc,hw1,hprod]
    have hUbound := hsize.trans hsum
    have hbound : (199*C+72)*K*kWidth K = 199*(C*K*kWidth K)+72*(K*kWidth K) := by ring
    rw [hbound]
    calc
      W.size  ≤  r+U.size+6 := hW
      _  ≤  _ := by omega

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement AppendixModels
theorem solution :
    ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K →
      ∃ (r a : ℕ) (W : Circuit CliffordT ((kWidth K+r)+a))
        (g : Fin (K+1) → EuclideanSpace ℂ (Qubits r)),
        r ≤ C*K*kWidth K ∧ a ≤ C*K*kWidth K ∧ W.size ≤ C*K*kWidth K ∧
        (∀ k, ‖g k‖=1) ∧
        projZero (act W.unitary (zeroKet ((kWidth K+r)+a))) =
          ∑ k : Fin (K+1), (Real.sqrt (((samplerEta K:ℝ)/3)^4*4^k.val/(k.val.factorial:ℝ)):ℂ) • kTensor (kWidth K) k (g k) :=
  taylor_base_assemble four_factorial_sampler clean_boolean_compile
