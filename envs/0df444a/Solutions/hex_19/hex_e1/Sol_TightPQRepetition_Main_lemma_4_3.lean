-- Prove2me | solution 1 for TightPQRepetition.Main.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:57:45.056597+00:00
-- url     : https://prove2.me/submissions/9b96edd1-143f-4f8f-8702-2aa02e5fc648

import Mathlib
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Definitions.hex_60.hex_a1.Def_TightPQRepetition_Main_Quantum
import Definitions.hex_68.hex_26.Def_TightPQRepetition_Main_Oracle
import Theorems.hex_7f.hex_44.Thm_TightPQRepetition_Main_lemma_4_1

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.Prob

open QAlgorithms Matrix TightPQRepetition.Main

lemma embedOp_mul_eq {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  classical
  ext y z
  simp only [embedOp, Matrix.mul_apply, Matrix.of_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let f : Qubits k → Qubits n := fun u a =>
      if h : ∃ b, w b = a then u h.choose else y a
    have hfw : ∀ u, f u ∘ w = u := by
      intro u; funext b
      have h : ∃ b', w b' = w b := ⟨b, rfl⟩
      have : h.choose = b := w.injective h.choose_spec
      simp [f, h, this]
    have hfo : ∀ u a, a ∉ Set.range w → f u a = y a := by
      intro u a ha
      have : ¬ ∃ b, w b = a := fun h => ha h
      simp [f, this]
    have hinj : Function.Injective f := fun u v h => by
      rw [← hfw u, ← hfw v, h]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = f u a := fun a ha => (hfo u a ha).symm
      have h2 : ∀ a : Fin n, a ∉ Set.range w → f u a = z a := fun a ha => by
        rw [hfo u a ha]; exact hyz a ha
      rw [if_pos h1, if_pos h2, hfw]
    · intro x _ hx
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx
        refine Finset.mem_image.2 ⟨x ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        by_cases ha : ∃ b, w b = a
        · simp only [f, dif_pos ha, Function.comp_apply, ha.choose_spec]
        · rw [hfo _ a ha]; exact h1 a ha
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    split_ifs with h1 h2
    · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hyz
    all_goals simp

lemma embedOp_star {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp A w) = embedOp (star A) w := by
  classical
  ext y z
  simp only [embedOp, Matrix.star_apply, Matrix.of_apply]
  have : (∀ a : Fin n, a ∉ Set.range w → z a = y a) ↔ (∀ a : Fin n, a ∉ Set.range w → y a = z a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (mt this.1 h), star_zero]

lemma embedOp_unitary {k n : ℕ} {A : Matrix (Qubits k) (Qubits k) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [embedOp_star, ← embedOp_mul_eq, hA, embedOp_one]

lemma circuit_unitary {n : ℕ} (c : QCircuit n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  unfold Circuit.unitary
  refine list_prod_mem (fun x hx => ?_)
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨g, _, rfl⟩ := hx
  exact embedOp_unitary g.mem.2 g.wires

lemma norm_act_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖act U v‖ = ‖v‖ := by
  have h : act U v = Matrix.toEuclideanLin U v := rfl
  have hU' : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have key : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [h, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have : Matrix.toEuclideanLin Uᴴ (Matrix.toEuclideanLin U v) = v := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hU']
    rw [this]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

end TightPQRepetition.Main.Dev.Prob
end

section
set_option autoImplicit false

/-! A small circuit-building library for `ComputedBySize`: netlists (`Net`), finite-state
transducers (`transducer_computedBySize`) and composition (`computedBySize_comp`). -/

namespace TightPQRepetition.Main.Dev.Circ

open TightPQRepetition.Main MIPRE.SAT

/-! ## Semantics of gate lists -/

/-! ## Netlists -/

/-! ## `Net` and `ComputedBySize` -/

/-! ## The `packOne` encoding -/

/-! ## Composition -/

/-! ## Finite-state transducers -/

section Machine

variable {N M : ℕ} (δ : Fin N → Bool → Fin N) (E : Fin N → Bool → Fin M → Bool) (q0 : Fin N)

end Machine

section Transducer

variable {σ : Type} (δ : σ → Bool → σ) (out : σ → Bool → Bits)

end Transducer

/-! ## Polynomial bounds -/

theorem polyBound_const (c : ℕ) : PolyBound (fun _ => c) := ⟨Polynomial.C c, fun _ => by simp⟩

theorem polyBound_id : PolyBound (fun n => n) := ⟨Polynomial.X, fun _ => by simp⟩

theorem polyBound_add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun n => by simpa using add_le_add (hP n) (hQ n)⟩

theorem polyBound_mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun n => by simpa using Nat.mul_le_mul (hP n) (hQ n)⟩

theorem polyBound_pow {f : ℕ → ℕ} (hf : PolyBound f) (k : ℕ) : PolyBound (fun n => f n ^ k) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ k, fun n => by simpa using Nat.pow_le_pow_left (hP n) k⟩

end TightPQRepetition.Main.Dev.Circ
end

section
set_option autoImplicit false

/-! Reversible simulation of netlists by circuits over `smallGates`, and precomposition of a
quantum distinguisher with a polynomial-size classical map (`exists_precompose`). -/

namespace TightPQRepetition.Main.Dev.Rev

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ

/-! ## The action of embedded operators on vectors -/

lemma embedOp_mulVec {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp M w *ᵥ v) y = ∑ u : Qubits k, M (y ∘ w) u * v (Function.extend w u y) := by
  classical
  have hfw : ∀ u : Qubits k, Function.extend w u y ∘ w = u := fun u =>
    funext fun b => w.injective.extend_apply u y b
  have hfo : ∀ (u : Qubits k) a, a ∉ Set.range w → Function.extend w u y a = y a :=
    fun u a ha => Function.extend_apply' u y a ha
  have hinj : Function.Injective (fun u : Qubits k => Function.extend w u y) := fun u u' h => by
    rw [← hfw u, ← hfw u']; exact congrArg (fun f => f ∘ w) h
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image fun u : Qubits k => Function.extend w u y))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = Function.extend w u y a :=
      fun a ha => (hfo u a ha).symm
    simp only [embedOp, Matrix.of_apply]
    rw [if_pos h1, hfw]
  · intro z _ hz
    simp only [embedOp, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h1
    apply hz
    refine Finset.mem_image.2 ⟨z ∘ w, Finset.mem_univ _, ?_⟩
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · rw [hfo _ a ha]; exact h1 a ha

/-- The permutation matrix of a map. -/
def permMat {ι : Type*} [DecidableEq ι] (f : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun y z => if y = f z then 1 else 0

lemma permMat_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) : permMat f ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · by_cases h : y = z
    · subst h; simp
    · rw [if_pos rfl, if_neg (fun e => h (hf.injective e)), Matrix.one_apply_ne h]
      simp
  · intro b _ hb
    rw [if_neg hb]; simp
  · simp

lemma embed_perm {k n : ℕ} (f : Qubits k → Qubits k) (hf : Function.Involutive f)
    (w : Fin k ↪ Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (permMat f) w *ᵥ v) y = v (Function.extend w (f (y ∘ w)) y) := by
  rw [embedOp_mulVec, Finset.sum_eq_single (f (y ∘ w))]
  · simp only [permMat, Matrix.of_apply]
    rw [if_pos (hf (y ∘ w)).symm, one_mul]
  · intro b _ hb
    simp only [permMat, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
  · simp

lemma embed_diag {k n : ℕ} (d : Qubits k → ℂ) (w : Fin k ↪ Fin n) (v : Qubits n → ℂ)
    (y : Qubits n) : (embedOp (Matrix.diagonal d) w *ᵥ v) y = d (y ∘ w) * v y := by
  rw [embedOp_mulVec, Finset.sum_eq_single (y ∘ w)]
  · rw [Matrix.diagonal_apply_eq]
    congr 2
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ ha
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul]
  · simp

/-! ## Wires -/

def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => t, fun a b _ => Subsingleton.elim a b⟩

def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

lemma extend_wire1 {n : ℕ} (t : Fin n) (u : Qubits 1) (y : Qubits n) :
    Function.extend (wire1 t) u y = Function.update y t (u 0) := by
  funext a
  by_cases ha : a = t
  · subst ha
    rw [Function.update_self]
    exact (wire1 a).injective.extend_apply u y 0
  · rw [Function.update_of_ne ha]
    exact Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => ha h.symm)

lemma extend_wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) (u : Qubits 2) (y : Qubits n) :
    Function.extend (wire2 c t h) u y = Function.update (Function.update y c (u 0)) t (u 1) := by
  funext a
  by_cases ht : a = t
  · subst ht
    rw [Function.update_self]
    exact (wire2 c a h).injective.extend_apply u y 1
  · rw [Function.update_of_ne ht]
    by_cases hc : a = c
    · subst hc
      rw [Function.update_self]
      exact (wire2 a t h).injective.extend_apply u y 0
    · rw [Function.update_of_ne hc]
      refine Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · exact hc hi.symm
      · exact ht hi.symm

/-! ## Gates -/

@[simp] lemma wire1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wire1 t i = t := rfl

@[simp] lemma wire2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := rfl

@[simp] lemma wire2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := rfl

def notBits (y : Qubits 1) : Qubits 1 := fun i => !y i

def cxBits (y : Qubits 2) : Qubits 2 := ![y 0, xor (y 1) (y 0)]

lemma notBits_inv : Function.Involutive notBits := fun y => by
  funext i; simp [notBits]

lemma cxBits_inv : Function.Involutive cxBits := fun y => by
  funext i
  fin_cases i <;> simp [cxBits]

def xG : Gate := ⟨1, permMat notBits⟩

def cxG : Gate := ⟨2, permMat cxBits⟩

noncomputable def hG : Gate := Gate.ofMatrix1 QAlgorithms.hadamard

def csDiag (s : ℂ) (y : Qubits 2) : ℂ := if y 0 && y 1 then s else 1

def csG (s : ℂ) : Gate := ⟨2, Matrix.diagonal (csDiag s)⟩

lemma xG_mem : xG ∈ smallGates := ⟨by show 1 ≤ 2; omega, permMat_unitary _ notBits_inv⟩

lemma cxG_mem : cxG ∈ smallGates := ⟨le_rfl, permMat_unitary _ cxBits_inv⟩

lemma csG_mem (s : ℂ) (hs : star s * s = 1) : csG s ∈ smallGates := by
  refine ⟨le_rfl, ?_⟩
  show Matrix.diagonal (csDiag s) ∈ Matrix.unitaryGroup (Qubits 2) ℂ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.star_apply, csDiag]
  split_ifs
  · exact hs
  · simp

lemma hG_mem : hG ∈ smallGates := by
  refine ⟨by show 1 ≤ 2; omega, ?_⟩
  show QAlgorithms.hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) ∈
    Matrix.unitaryGroup (Qubits 1) ℂ
  have hh : star QAlgorithms.hadamard = QAlgorithms.hadamard := by
    ext a b
    cases a <;> cases b <;> simp [QAlgorithms.hadamard, Complex.conj_ofReal]
  have e : (fun b : Qubits 1 => b 0) = (Equiv.funUnique (Fin 1) Bool) := rfl
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, e,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, hh,
    hadamard_mul_self, Matrix.submatrix_one_equiv]

def xApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨xG, xG_mem, wire1 t⟩

def cxApp {n : ℕ} (c t : Fin n) (h : c ≠ t) : GateApp smallGates n := ⟨cxG, cxG_mem, wire2 c t h⟩

noncomputable def hApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨hG, hG_mem, wire1 t⟩

def csApp {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t) :
    GateApp smallGates n := ⟨csG s, csG_mem s hs, wire2 c t h⟩

/-! ## Circuit actions -/

/-- The circuit `c` acts on state vectors by `v ↦ v ∘ f`. -/
def Acts {n : ℕ} (c : QCircuit n) (f : Qubits n → Qubits n) : Prop :=
  ∀ v : Qubits n → ℂ, c.unitary *ᵥ v = fun y => v (f y)

lemma unitary_append {n : ℕ} (c d : QCircuit n) :
    Circuit.unitary (c ++ d) = Circuit.unitary d * Circuit.unitary c := by
  simp [Circuit.unitary]

lemma unitary_cons {n : ℕ} (g : GateApp smallGates n) (c : QCircuit n) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

lemma unitary_nil {n : ℕ} : Circuit.unitary ([] : QCircuit n) = 1 := rfl

/-- `c` xors the value `h y` into the wire `t`. -/
def XorsInto {n : ℕ} (c : QCircuit n) (t : Fin n) (h : Qubits n → Bool) : Prop :=
  Acts c (fun y => Function.update y t (xor (y t) (h y)))

lemma xApp_xors {n : ℕ} (t : Fin n) : XorsInto [xApp t] t (fun _ => true) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat notBits) (wire1 t) *ᵥ v) y = _
  rw [embed_perm _ notBits_inv, extend_wire1]
  simp [notBits]

lemma cxApp_xors {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    XorsInto [cxApp c t h] t (fun y => y c) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat cxBits) (wire2 c t h) *ᵥ v) y = _
  rw [embed_perm _ cxBits_inv, extend_wire2]
  have e0 : cxBits (y ∘ wire2 c t h) 0 = y c := by simp [cxBits]
  have e1 : cxBits (y ∘ wire2 c t h) 1 = xor (y t) (y c) := by simp [cxBits]
  rw [e0, e1, Function.update_eq_self]

lemma csApp_mulVec {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (csApp s hs c t h).gate.mat (csApp s hs c t h).wires *ᵥ v) y =
      (if y c && y t then s else 1) * v y := by
  show (embedOp (Matrix.diagonal (csDiag s)) (wire2 c t h) *ᵥ v) y = _
  rw [embed_diag]
  simp [csDiag]

lemma hApp_mulVec {n : ℕ} (t : Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v) y =
      ∑ b : Bool, QAlgorithms.hadamard (y t) b * v (Function.update y t b) := by
  show (embedOp hG.mat (wire1 t) *ᵥ v) y = _
  refine (embedOp_mulVec (k := 1) _ _ _ _).trans ?_
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun u => ?_)
  rw [extend_wire1]
  rfl

lemma cx_mulVec {n : ℕ} (c t : Fin n) (h : c ≠ t) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (cxApp c t h).gate.mat (cxApp c t h).wires *ᵥ v) y =
      v (Function.update y t (xor (y t) (y c))) := by
  have := congrFun (cxApp_xors c t h v) y
  rwa [unitary_cons, unitary_nil, one_mul] at this

lemma I_unit : star Complex.I * Complex.I = 1 := by simp

lemma negI_unit : star (-Complex.I) * (-Complex.I) = 1 := by simp

/-- Toffoli from Hadamards, controlled phases and CNOTs. -/
noncomputable def toffoli {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    QCircuit n :=
  [hApp t, csApp Complex.I I_unit b t hbt, cxApp a b hab,
    csApp (-Complex.I) negI_unit b t hbt, cxApp a b hab, csApp Complex.I I_unit a t hat, hApp t]

lemma toffoli_xors {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    XorsInto (toffoli a b t hab hat hbt) t (fun y => y a && y b) := by
  intro v
  simp only [toffoli, unitary_cons, unitary_nil, one_mul, ← Matrix.mulVec_mulVec]
  generalize hw : embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v = w
  -- the middle part is the diagonal CCZ
  have mid : ∀ w : Qubits n → ℂ,
      embedOp (csApp Complex.I I_unit a t hat).gate.mat (csApp Complex.I I_unit a t hat).wires *ᵥ
        (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
          (embedOp (csApp (-Complex.I) negI_unit b t hbt).gate.mat
              (csApp (-Complex.I) negI_unit b t hbt).wires *ᵥ
            (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
              (embedOp (csApp Complex.I I_unit b t hbt).gate.mat
                (csApp Complex.I I_unit b t hbt).wires *ᵥ w)))) =
      fun y => (if y a && y b && y t then -1 else 1) * w y := by
    intro w
    funext y
    rw [csApp_mulVec, cx_mulVec, csApp_mulVec, cx_mulVec, csApp_mulVec]
    have hba : b ≠ a := hab.symm
    have htb : t ≠ b := hbt.symm
    have e : Function.update (Function.update y b (xor (y b) (y a))) b
        (xor ((Function.update y b (xor (y b) (y a))) b)
          ((Function.update y b (xor (y b) (y a))) a)) = y := by
      rw [Function.update_self, Function.update_of_ne hab, Function.update_idem]
      have : xor (xor (y b) (y a)) (y a) = y b := by cases y a <;> cases y b <;> rfl
      rw [this, Function.update_eq_self]
    rw [e, Function.update_self, Function.update_of_ne htb, ← mul_assoc, ← mul_assoc]
    congr 1
    cases y a <;> cases y b <;> cases y t <;> simp
  rw [mid w]
  funext y
  rw [hApp_mulVec]
  subst hw
  simp only [hApp_mulVec, Function.update_self, Function.update_idem,
    Function.update_of_ne hat, Function.update_of_ne hbt]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have key : ∀ (p q r : Bool) (f : Bool → ℂ),
      ∑ c : Bool, QAlgorithms.hadamard r c * ((if p && q && c then (-1 : ℂ) else 1) *
        ∑ d : Bool, QAlgorithms.hadamard c d * f d) = f (xor r (p && q)) := by
    intro p q r f
    have h3 : ∀ z : ℂ, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z) = 2⁻¹ * z :=
      fun z => by rw [← mul_assoc, h2]
    cases p <;> cases q <;> cases r <;>
      simp [Fintype.sum_bool, QAlgorithms.hadamard, mul_add, mul_left_comm, h3, h2] <;> ring
  exact key (y a) (y b) (y t) (fun d => v (Function.update y t d))

/-! ## Netlist simulation -/

/-! ## Copying classical values into wires -/

/-! ## Running a circuit on a sub-register -/

/-- A gate placed on the wires `e` of a bigger register. -/
def shiftGate {k n : ℕ} (e : Fin k ↪ Fin n) (g : GateApp smallGates k) : GateApp smallGates n :=
  ⟨g.gate, g.mem, g.wires.trans e⟩

/-! ## Precomposition of a distinguisher -/

/-! ## Wirings: strings whose bits are constants or bits of a netlist output -/

end TightPQRepetition.Main.Dev.Rev
end

section
set_option autoImplicit false

/-! Linear-algebra part of Lemma 4.3: the sample register, the returned state, the reflection
oracle and the trace-distance bound. -/

namespace TightPQRepetition.Main.Dev.L43

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Rev
open scoped ComplexConjugate ComplexOrder

/-! ## Sums over registers -/

lemma sum_append {a b : ℕ} {β : Type*} [AddCommMonoid β] (F : Qubits (a + b) → β) :
    ∑ y, F y = ∑ s : Qubits a, ∑ t : Qubits b, F (Fin.append s t) := by
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_assemble {c L i : ℕ} {β : Type*} [AddCommMonoid β]
    (F : Qubits (OREIWires c L i) → β) :
    ∑ y, F y = ∑ o : Qubits 1, ∑ r : Qubits c, ∑ e : Qubits L, ∑ x : Qubits i,
      F (assemble o r e x) := by
  rw [sum_append (a := 1 + c + L) (b := i), sum_append (a := 1 + c) (b := L),
    sum_append (a := 1) (b := c)]
  rfl

@[simp] lemma sliceO_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceO (assemble o r e x) = o := by
  funext a; simp [sliceO, assemble]

@[simp] lemma sliceR_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceR (assemble o r e x) = r := by
  funext a; simp only [sliceR, assemble, Fin.append_left, Fin.append_right]

@[simp] lemma sliceE_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceE (assemble o r e x) = e := by
  funext a; simp only [sliceE, assemble, Fin.append_left, Fin.append_right]

@[simp] lemma sliceI_assemble {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L)
    (x : Qubits i) : sliceI (assemble o r e x) = x := by
  funext a; simp only [sliceI, assemble, Fin.append_right]

/-! ## The sample state -/

noncomputable abbrev amp (c L : ℕ) (f : Bits → Bits) := sampleAmp c L f

/-- The sampler writes `L` bits on `c` coins. -/
def Good (c L : ℕ) (f : Bits → Bits) : Prop := ∀ r : Bits, r.length = c → (f r).length = L

lemma sum_amp {c L : ℕ} {f : Bits → Bits} (hf : Good c L f) :
    ∑ r : Qubits c, ∑ e : Qubits L, Complex.normSq (amp c L f r e) = 1 := by
  have key : ∀ r : Qubits c, ∑ e : Qubits L, Complex.normSq (amp c L f r e) = ((2 : ℝ) ^ c)⁻¹ := by
    intro r
    have hl : (f (toBits r)).length = L := hf _ (by simp [toBits])
    let e0 : Qubits L := fun j => (f (toBits r))[j.val]'(by rw [hl]; exact j.2)
    have he0 : toBits e0 = f (toBits r) := by
      refine List.ext_getElem (List.length_ofFn.trans hl.symm) (fun k h1 h2 => ?_)
      simp [toBits, e0]
    rw [Finset.sum_eq_single e0]
    · unfold amp sampleAmp
      rw [if_pos he0, Complex.normSq_ofReal, ← mul_inv, ← mul_pow,
        Real.mul_self_sqrt (by norm_num)]
    · intro e _ he
      unfold amp sampleAmp
      rw [if_neg, map_zero]
      intro h
      exact he (List.ofFn_injective (h.trans he0.symm))
    · simp
  rw [Finset.sum_congr rfl (fun r _ => key r)]
  simp

lemma sum_amp_C {c L : ℕ} {f : Bits → Bits} (hf : Good c L f) :
    ∑ r : Qubits c, ∑ e : Qubits L, conj (amp c L f r e) * amp c L f r e = 1 := by
  have := congrArg (fun t : ℝ => (t : ℂ)) (sum_amp hf)
  simpa [Complex.normSq_eq_conj_mul_self] using this

/-- `⟨D|ψ(o, ·, ·, x)⟩`. -/
noncomputable def uvec (c L i : ℕ) (f : Bits → Bits) (v : Qubits (OREIWires c L i) → ℂ)
    (p : Qubits 1 × Qubits i) : ℂ :=
  ∑ r : Qubits c, ∑ e : Qubits L, conj (amp c L f r e) * v (assemble p.1 r e p.2)

lemma proj_apply (c L i : ℕ) (f : Bits → Bits) (v : Qubits (OREIWires c L i) → ℂ)
    (o : Qubits 1) (r : Qubits c) (e : Qubits L) (x : Qubits i) :
    (sampleProj c L i f *ᵥ v) (assemble o r e x) = amp c L f r e * uvec c L i f v (o, x) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_assemble]
  have h : ∀ (o' : Qubits 1) (r' : Qubits c) (e' : Qubits L) (x' : Qubits i),
      sampleProj c L i f (assemble o r e x) (assemble o' r' e' x') * v (assemble o' r' e' x') =
      if o = o' then (if x = x' then
        amp c L f r e * (conj (amp c L f r' e') * v (assemble o' r' e' x')) else 0) else 0 := by
    intro o' r' e' x'
    simp only [sampleProj, Matrix.of_apply, sliceO_assemble, sliceI_assemble, sliceR_assemble,
      sliceE_assemble, ite_and]
    split_ifs <;> simp [amp, mul_assoc]
  simp only [h]
  rw [Finset.sum_eq_single o]
  · simp only [if_true, Finset.sum_ite_eq, Finset.mem_univ, uvec, Finset.mul_sum]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

noncomputable def nsq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

lemma norm_sq_toLp {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = nsq v := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq _).symm

lemma nsq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma sum_assemble' {c L i : ℕ} {β : Type*} [AddCommMonoid β]
    (F : Qubits (OREIWires c L i) → β) :
    ∑ y, F y = ∑ p : Qubits 1 × Qubits i, ∑ r : Qubits c, ∑ e : Qubits L,
      F (assemble p.1 r e p.2) := by
  rw [sum_assemble, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Qubits i)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (Finset.sum_comm (s := (Finset.univ : Finset (Qubits i)))).symm

lemma sum_amp_mul {c L : ℕ} {f : Bits → Bits} (hf : Good c L f) (z : ℂ) :
    ∑ r : Qubits c, ∑ e : Qubits L, Complex.normSq (amp c L f r e * z) = Complex.normSq z := by
  simp only [Complex.normSq_mul, ← Finset.sum_mul]
  rw [sum_amp hf, one_mul]

lemma nsq_proj {c L i : ℕ} {f : Bits → Bits} (hf : Good c L f)
    (v : Qubits (OREIWires c L i) → ℂ) :
    nsq (sampleProj c L i f *ᵥ v) = nsq (uvec c L i f v) := by
  unfold nsq
  rw [sum_assemble']
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [proj_apply]
  exact sum_amp_mul hf _

/-- Pythagoras for the projection onto the sample state. -/
lemma nsq_split {c L i : ℕ} {f : Bits → Bits} (hf : Good c L f)
    (v : Qubits (OREIWires c L i) → ℂ) :
    nsq v = nsq (uvec c L i f v) + nsq (v - sampleProj c L i f *ᵥ v) := by
  rw [← nsq_proj hf v]
  set P := sampleProj c L i f *ᵥ v with hP
  have cross : ∑ y, conj (P y) * (v y - P y) = 0 := by
    rw [sum_assemble']
    refine Finset.sum_eq_zero fun p _ => ?_
    have h : ∀ r e, conj (P (assemble p.1 r e p.2)) *
        (v (assemble p.1 r e p.2) - P (assemble p.1 r e p.2)) =
        conj (uvec c L i f v p) * (conj (amp c L f r e) * v (assemble p.1 r e p.2)) -
          conj (uvec c L i f v p) * uvec c L i f v p * (conj (amp c L f r e) * amp c L f r e) := by
      intro r e
      rw [hP, proj_apply]
      simp only [map_mul, Prod.mk.eta]
      ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_amp_C hf, mul_one]
    exact sub_self _
  have key : ∀ y, (Complex.normSq (v y) : ℂ) =
      Complex.normSq (P y) + Complex.normSq (v y - P y) +
        (conj (P y) * (v y - P y) + conj (conj (P y) * (v y - P y))) := by
    intro y
    simp only [Complex.normSq_eq_conj_mul_self, map_mul, map_sub, Complex.conj_conj]
    ring
  have : ((nsq v : ℝ) : ℂ) = ((nsq P + nsq (v - P) : ℝ) : ℂ) := by
    unfold nsq
    push_cast
    rw [Finset.sum_congr rfl (fun y _ => key y)]
    simp only [Finset.sum_add_distrib, ← map_sum, cross, map_zero, add_zero, Pi.sub_apply]
  exact_mod_cast this

/-! ## The returned state -/

lemma returnedState_apply {c L i : ℕ} {f : Bits → Bits} (hf : Good c L f)
    (ψ : EuclideanSpace ℂ (Qubits (OREIWires c L i))) (p q : Qubits 1 × Qubits i) :
    returnedState c L i f ψ p q =
      uvec c L i f (WithLp.ofLp ψ) p * conj (uvec c L i f (WithLp.ofLp ψ) q) := by
  simp only [returnedState, Matrix.of_apply, act, proj_apply, Prod.mk.eta]
  have h : ∀ (r : Qubits c) (e : Qubits L),
      amp c L f r e * uvec c L i f (WithLp.ofLp ψ) p *
        conj (amp c L f r e * uvec c L i f (WithLp.ofLp ψ) q) =
      (conj (amp c L f r e) * amp c L f r e) *
        (uvec c L i f (WithLp.ofLp ψ) p * conj (uvec c L i f (WithLp.ofLp ψ) q)) := by
    intro r e
    rw [map_mul]; ring
  simp only [h, ← Finset.sum_mul]
  rw [sum_amp_C hf, one_mul]

lemma failWeight {c L i : ℕ} {f : Bits → Bits} (hf : Good c L f)
    (ψ : EuclideanSpace ℂ (Qubits (OREIWires c L i))) (hψ : nsq (WithLp.ofLp ψ) = 1) :
    ‖act (1 - sampleProj c L i f) ψ‖ ^ 2 = 1 - nsq (uvec c L i f (WithLp.ofLp ψ)) := by
  unfold act
  rw [norm_sq_toLp, Matrix.sub_mulVec, Matrix.one_mulVec]
  have := nsq_split hf (WithLp.ofLp ψ)
  linarith

/-! ## The reflection oracle -/

/-- The wires `ORE`. -/
def ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) : Qubits (1 + c + L) :=
  Fin.append (Fin.append o r) e

lemma sum_ore {c L : ℕ} {β : Type*} [AddCommMonoid β] (F : Qubits (1 + c + L) → β) :
    ∑ s, F s = ∑ o : Qubits 1, ∑ r : Qubits c, ∑ e : Qubits L, F (ore o r e) := by
  rw [sum_append (a := 1 + c) (b := L), sum_append (a := 1) (b := c)]
  rfl

lemma assemble_eq {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) (x : Qubits i) :
    assemble o r e x = Fin.append (ore o r e) x := rfl

lemma ore_surj {c L : ℕ} (s : Qubits (1 + c + L)) : ∃ o r e, s = ore (c := c) (L := L) o r e := by
  obtain ⟨⟨a, e⟩, h⟩ := (Fin.appendEquiv (α := Bool) (1 + c) L).surjective s
  obtain ⟨⟨o, r⟩, h'⟩ := (Fin.appendEquiv (α := Bool) 1 c).surjective a
  refine ⟨o, r, e, ?_⟩
  rw [← h, ← h']; rfl

@[simp] lemma oreFlag_ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) :
    oreFlag (ore o r e) = o 0 := by
  simp only [oreFlag, ore, Fin.append_left]

@[simp] lemma oreCoins_ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) :
    oreCoins (ore o r e) = r := by
  funext a; simp only [oreCoins, ore, Fin.append_left, Fin.append_right]

@[simp] lemma oreSample_ore {c L : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) :
    oreSample (ore o r e) = e := by
  funext a; simp only [oreSample, ore, Fin.append_right]

def neg1 (o : Qubits 1) : Qubits 1 := fun a => !o a

noncomputable def inD (c L : ℕ) (f : Bits → Bits) (v : Qubits (1 + c + L) → ℂ) (o : Qubits 1) : ℂ :=
  ∑ r : Qubits c, ∑ e : Qubits L, conj (amp c L f r e) * v (ore o r e)

lemma sum_q1 {β : Type*} [AddCommMonoid β] (F : Qubits 1 → β) (o : Qubits 1) :
    ∑ o', F o' = F o + F (neg1 o) := by
  have h : (Finset.univ : Finset (Qubits 1)) = {o, neg1 o} := by
    symm
    rw [Finset.eq_univ_iff_forall]
    intro p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases hp : p 0 <;> cases ho : o 0
    · left; funext a; rw [Subsingleton.elim a 0, hp, ho]
    · right; funext a; rw [Subsingleton.elim a 0, hp]; simp [neg1, ho]
    · right; funext a; rw [Subsingleton.elim a 0, hp]; simp [neg1, ho]
    · left; funext a; rw [Subsingleton.elim a 0, hp, ho]
  rw [h, Finset.sum_pair]
  intro e
  have := congrFun e 0
  cases ho : o 0 <;> simp [neg1, ho] at this

lemma refl_mulVec (c L : ℕ) (f : Bits → Bits) (v : Qubits (1 + c + L) → ℂ)
    (o : Qubits 1) (r : Qubits c) (e : Qubits L) :
    (reflectionOracle c L f *ᵥ v) (ore o r e) =
      v (ore o r e) - amp c L f r e * (inD c L f v o - inD c L f v (neg1 o)) := by
  have h : ∀ (o' : Qubits 1) (r' : Qubits c) (e' : Qubits L),
      reflectionOracle c L f (ore o r e) (ore o' r' e') * v (ore o' r' e') =
      (1 : Matrix _ _ ℂ) (ore o r e) (ore o' r' e') * v (ore o' r' e') +
        (if o 0 = o' 0 then -1 else 1) *
          (amp c L f r e * (conj (amp c L f r' e') * v (ore o' r' e'))) := by
    intro o' r' e'
    simp only [reflectionOracle, Matrix.of_apply, oreFlag_ore, oreCoins_ore, oreSample_ore]
    split_ifs with h
    · simp only [amp]; ring
    · have : ore o r e ≠ ore o' r' e' := fun he => h (by
        have := congrArg oreFlag he
        simpa using this)
      rw [Matrix.one_apply_ne this]
      simp only [amp]; ring
  have one : ∑ o' : Qubits 1, ∑ r' : Qubits c, ∑ e' : Qubits L,
      (1 : Matrix _ _ ℂ) (ore o r e) (ore o' r' e') * v (ore o' r' e') = v (ore o r e) := by
    rw [← sum_ore (fun s => (1 : Matrix _ _ ℂ) (ore o r e) s * v s)]
    have := congrFun (Matrix.one_mulVec v) (ore o r e)
    simpa [Matrix.mulVec, dotProduct] using this
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_ore]
  simp only [h, Finset.sum_add_distrib, one, ← Finset.mul_sum]
  rw [sum_q1 _ o, if_pos rfl, if_neg (by cases ho : o 0 <;> simp [neg1, ho])]
  simp only [inD, Finset.mul_sum, neg_one_mul, one_mul, mul_assoc]
  rw [mul_sub]
  simp only [Finset.mul_sum, Finset.sum_neg_distrib]
  ring

lemma inD_refl {c L : ℕ} {f : Bits → Bits} (hf : Good c L f) (v : Qubits (1 + c + L) → ℂ)
    (o : Qubits 1) : inD c L f (reflectionOracle c L f *ᵥ v) o = inD c L f v (neg1 o) := by
  have h : ∀ r e, conj (amp c L f r e) * (reflectionOracle c L f *ᵥ v) (ore o r e) =
      conj (amp c L f r e) * v (ore o r e) -
        (conj (amp c L f r e) * amp c L f r e) * (inD c L f v o - inD c L f v (neg1 o)) := by
    intro r e
    rw [refl_mulVec]; ring
  conv_lhs => unfold inD
  simp only [h, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [sum_amp_C hf, one_mul]
  simp only [inD]
  ring

lemma refl_unitary {c L : ℕ} {f : Bits → Bits} (hf : Good c L f) :
    reflectionOracle c L f ∈ Matrix.unitaryGroup (Qubits (1 + c + L)) ℂ := by
  have hs : star (reflectionOracle c L f) = reflectionOracle c L f := by
    ext y z
    simp only [Matrix.star_apply, reflectionOracle, Matrix.of_apply]
    have e1 : (1 : Matrix (Qubits (1 + c + L)) (Qubits (1 + c + L)) ℂ) z y =
        (1 : Matrix (Qubits (1 + c + L)) (Qubits (1 + c + L)) ℂ) y z := by
      simp only [Matrix.one_apply, eq_comm]
    have e2 : star ((1 : Matrix (Qubits (1 + c + L)) (Qubits (1 + c + L)) ℂ) y z) =
        (1 : Matrix (Qubits (1 + c + L)) (Qubits (1 + c + L)) ℂ) y z := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    by_cases h : oreFlag y = oreFlag z
    · rw [if_pos h, if_pos h.symm, e1, star_sub, e2, star_mul']
      simp [mul_comm]
    · rw [if_neg h, if_neg (Ne.symm h), star_mul']
      simp [mul_comm]
  rw [Matrix.mem_unitaryGroup_iff', hs]
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  funext s
  obtain ⟨o, r, e, rfl⟩ := ore_surj s
  rw [refl_mulVec, inD_refl hf, inD_refl hf, refl_mulVec]
  have : neg1 (neg1 o) = o := by funext a; simp [neg1]
  rw [this]; ring

/-- The oracle applied to the `ORE` wires of `ORE X`. -/
lemma fib_castAdd {k m : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (v : Qubits (k + m) → ℂ)
    (s : Qubits k) (x : Qubits m) :
    (embedOp M (Fin.castAddEmb m) *ᵥ v) (Fin.append s x) =
      (M *ᵥ fun s' => v (Fin.append s' x)) s := by
  rw [embedOp_mulVec]
  have h1 : (Fin.append s x) ∘ (Fin.castAddEmb m) = s := by
    funext a; simp [Fin.castAddEmb]
  have h2 : ∀ u : Qubits k, Function.extend (Fin.castAddEmb m) u (Fin.append s x) =
      Fin.append u x := by
    intro u
    funext a
    induction a using Fin.addCases with
    | left a =>
      have : Fin.castAdd m a = Fin.castAddEmb m a := rfl
      rw [Fin.append_left, this, (Fin.castAddEmb m).injective.extend_apply]
    | right b =>
      rw [Fin.append_right, Function.extend_apply', Fin.append_right]
      rintro ⟨a, ha⟩
      have := congrArg Fin.val ha
      simp [Fin.castAddEmb] at this
      omega
  simp only [h1, h2]
  rfl

lemma query_apply (c L i : ℕ) (f : Bits → Bits) (v : Qubits (OREIWires c L i) → ℂ)
    (o : Qubits 1) (r : Qubits c) (e : Qubits L) (x : Qubits i) :
    (embedOp (reflectionOracle c L f) (oreWires c L i) *ᵥ v) (assemble o r e x) =
      v (assemble o r e x) -
        amp c L f r e * (uvec c L i f v (o, x) - uvec c L i f v (neg1 o, x)) := by
  have h : oreWires c L i = Fin.castAddEmb (n := 1 + c + L) i := by
    ext a; rfl
  rw [h, assemble_eq, fib_castAdd, refl_mulVec]
  rfl

/-! ## The trace distance bound -/

lemma traceNorm_eq {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    WildeQIT.traceNorm A =
      ∑ k, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k) := by
  have hP : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH := Matrix.isHermitian_conjTranspose_mul_self A
  unfold WildeQIT.traceNorm
  open scoped MatrixOrder in
  have h0 : (0 : Matrix α α ℂ) ≤ Aᴴ * A := Matrix.nonneg_iff_posSemidef.2 hP
  open scoped MatrixOrder in
  rw [CFC.sqrt_eq_real_sqrt _ h0, cfcₙ_eq_cfc, hH.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ => by simp

lemma traceNorm_nonneg {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    0 ≤ WildeQIT.traceNorm A := by
  rw [traceNorm_eq]
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma traceNorm_sq_le {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    WildeQIT.traceNorm A ^ 2 ≤ (A.rank : ℝ) * ∑ p, ∑ q, Complex.normSq (A p q) := by
  classical
  have hP : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH := Matrix.isHermitian_conjTranspose_mul_self A
  set ev := hH.eigenvalues with hev
  have hnn : ∀ k, 0 ≤ ev k := fun k => hP.eigenvalues_nonneg k
  set S := Finset.univ.filter (fun k => ev k ≠ 0) with hS
  have hcard : S.card = A.rank := by
    rw [← Matrix.rank_conjTranspose_mul_self, hH.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
  have h1 : WildeQIT.traceNorm A = ∑ k ∈ S, Real.sqrt (ev k) := by
    rw [traceNorm_eq, hS, Finset.sum_filter_of_ne]
    intro k _ h he
    apply h
    rw [he, Real.sqrt_zero]
  have h2 : ∑ k, ev k = ∑ p, ∑ q, Complex.normSq (A p q) := by
    have := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [Complex.re_sum] at this
    simp only [Complex.coe_algebraMap, Complex.ofReal_re] at this
    refine this.symm.trans ?_
    rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_apply]
    simp [Complex.normSq_apply, Complex.mul_re]
  rw [h1]
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  rw [hcard, ← h2]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have : ∑ k ∈ S, Real.sqrt (ev k) ^ 2 = ∑ k ∈ S, ev k :=
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hnn k)
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k

/-- `⟨u|w⟩`. -/
noncomputable def ip {β : Type*} [Fintype β] (u w : β → ℂ) : ℂ := ∑ x, conj (u x) * w x

lemma ip_self {β : Type*} [Fintype β] (u : β → ℂ) : ip u u = (nsq u : ℂ) := by
  unfold ip nsq
  push_cast
  exact Finset.sum_congr rfl fun x _ => (Complex.normSq_eq_conj_mul_self).symm

lemma conj_ip {β : Type*} [Fintype β] (u w : β → ℂ) : conj (ip u w) = ip w u := by
  unfold ip
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]

lemma sum_sum_factor {β : Type*} [Fintype β] (a b d e : β → ℂ) :
    ∑ p, ∑ q, a p * b p * (d q * e q) = (∑ p, a p * b p) * ∑ q, d q * e q := by
  rw [Finset.sum_mul_sum]

/-- The squared Frobenius norm of `|u⟩⟨u| - |w⟩⟨w|`. -/
lemma frob_diff {β : Type*} [Fintype β] (u w : β → ℂ) :
    ∑ p, ∑ q, Complex.normSq (u p * conj (u q) - w p * conj (w q)) =
      nsq u ^ 2 + nsq w ^ 2 - 2 * Complex.normSq (ip u w) := by
  have key : ∀ p q, ((Complex.normSq (u p * conj (u q) - w p * conj (w q)) : ℝ) : ℂ) =
      conj (u p) * u p * (conj (u q) * u q) + conj (w p) * w p * (conj (w q) * w q)
        - conj (u p) * w p * (conj (w q) * u q) - conj (w p) * u p * (conj (u q) * w q) := by
    intro p q
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [map_sub, map_mul, Complex.conj_conj]
    ring
  have : ((∑ p, ∑ q, Complex.normSq (u p * conj (u q) - w p * conj (w q)) : ℝ) : ℂ) =
      ((nsq u ^ 2 + nsq w ^ 2 - 2 * Complex.normSq (ip u w) : ℝ) : ℂ) := by
    push_cast
    simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_sum_factor, sum_sum_factor, sum_sum_factor, sum_sum_factor]
    rw [Complex.normSq_eq_conj_mul_self, conj_ip]
    simp only [← ip.eq_def, ip_self]
    ring
  exact_mod_cast this

/-- The Lagrange identity behind the SWAP test. -/
lemma lagrange {β : Type*} [Fintype β] (u w : β → ℂ) :
    ∑ p, ∑ q, Complex.normSq (u q * w p - u p * w q) =
      2 * (nsq u * nsq w - Complex.normSq (ip u w)) := by
  have key : ∀ p q, ((Complex.normSq (u q * w p - u p * w q) : ℝ) : ℂ) =
      conj (w p) * w p * (conj (u q) * u q) + conj (u p) * u p * (conj (w q) * w q)
        - conj (w p) * u p * (conj (u q) * w q) - conj (u p) * w p * (conj (w q) * u q) := by
    intro p q
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [map_sub, map_mul]
    ring
  have : ((∑ p, ∑ q, Complex.normSq (u q * w p - u p * w q) : ℝ) : ℂ) =
      ((2 * (nsq u * nsq w - Complex.normSq (ip u w)) : ℝ) : ℂ) := by
    push_cast
    simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_sum_factor, sum_sum_factor, sum_sum_factor, sum_sum_factor]
    rw [Complex.normSq_eq_conj_mul_self, conj_ip]
    simp only [← ip.eq_def, ip_self]
    ring
  exact_mod_cast this

/-- The trace distance of two flagged pure states. -/
lemma TD_flagged_sq {β : Type} [Fintype β] [DecidableEq β] (u w : β → ℂ) (ρ σ : Matrix β β ℂ)
    (hρ : ∀ p q, ρ p q = u p * conj (u q)) (hσ : ∀ p q, σ p q = w p * conj (w q)) :
    TD (flagged (1 - nsq u) ρ) (flagged (1 - nsq w) σ) ^ 2 ≤
      (3 / 4) * (2 * (nsq u - nsq w) ^ 2 + 2 * (nsq u * nsq w - Complex.normSq (ip u w))) := by
  set A := flagged (1 - nsq u) ρ - flagged (1 - nsq w) σ with hA
  let δ : ℂ := (nsq w : ℂ) - nsq u
  let U : Option β → ℂ := fun p => p.elim 0 u
  let W : Option β → ℂ := fun p => p.elim 0 w
  let N : Option β → ℂ := fun p => p.elim 1 (fun _ => 0)
  let B : Matrix (Option β) (Fin 3) ℂ := Matrix.of fun p k => ![N p, U p, W p] k
  let C : Matrix (Fin 3) (Option β) ℂ := Matrix.of fun k q =>
    ![δ * N q, conj (U q), -conj (W q)] k
  have e : A = B * C := by
    ext p q
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    cases p <;> cases q <;>
      simp [hA, flagged, B, C, U, W, N, δ, hρ, hσ, sub_eq_add_neg]
    all_goals ring
  have hrank : A.rank ≤ 3 := by
    rw [e]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width B)
  have hfrob : ∑ p, ∑ q, Complex.normSq (A p q) =
      2 * (nsq u - nsq w) ^ 2 + 2 * (nsq u * nsq w - Complex.normSq (ip u w)) := by
    have e1 : A none none = ((nsq w - nsq u : ℝ) : ℂ) := by
      simp [hA, flagged]
    have e2 : ∀ q, A none (some q) = 0 := fun q => by simp [hA, flagged]
    have e3 : ∀ p, A (some p) none = 0 := fun p => by simp [hA, flagged]
    have e4 : ∀ p q, A (some p) (some q) = u p * conj (u q) - w p * conj (w q) :=
      fun p q => by simp [hA, flagged, hρ, hσ]
    simp only [Fintype.sum_option, e1, e2, e3, e4, map_zero, Finset.sum_const_zero, add_zero,
      zero_add]
    rw [frob_diff, Complex.normSq_ofReal]
    ring
  have h := traceNorm_sq_le A
  rw [hfrob] at h
  have hnn : 0 ≤ 2 * (nsq u - nsq w) ^ 2 + 2 * (nsq u * nsq w - Complex.normSq (ip u w)) := by
    rw [← hfrob]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h3 : (A.rank : ℝ) ≤ 3 := by exact_mod_cast hrank
  have := h.trans (mul_le_mul_of_nonneg_right h3 hnn)
  unfold TD
  rw [← hA, mul_pow]
  linarith

end TightPQRepetition.Main.Dev.L43
end

section
set_option autoImplicit false

/-! Circuit part of Lemma 4.3: register splitting, gadgets and the layout of the two distinguishers. -/

namespace TightPQRepetition.Main.Dev.L43

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Rev
open TightPQRepetition.Main.Dev.Prob
open scoped ComplexConjugate ComplexOrder

/-! ## Splitting a big register into an old part and a new part -/

section Join
variable {n m N : ℕ} (h : n + m = N)

def join (z : Qubits n) (x : Qubits m) : Qubits N := fun a => Fin.append z x (Fin.cast h.symm a)

def el : Fin n ↪ Fin N :=
  ⟨fun a => Fin.cast h (Fin.castAdd m a), fun a b e => by
    have := congrArg Fin.val e
    simp at this
    exact Fin.ext this⟩

def er : Fin m ↪ Fin N :=
  ⟨fun a => Fin.cast h (Fin.natAdd n a), fun a b e => by
    have := congrArg Fin.val e
    simp at this
    exact Fin.ext this⟩

lemma el_val (a : Fin n) : (el h a).val = a.val := rfl

lemma er_val (k : Fin m) : (er h k).val = n + k.val := rfl

@[simp] lemma join_el (z : Qubits n) (x : Qubits m) (a : Fin n) : join h z x (el h a) = z a := by
  subst h; exact Fin.append_left z x a

@[simp] lemma join_er (z : Qubits n) (x : Qubits m) (k : Fin m) : join h z x (er h k) = x k := by
  subst h; exact Fin.append_right z x k

lemma wire_cases (a : Fin N) : (∃ b, a = el h b) ∨ (∃ k, a = er h k) := by
  by_cases ha : a.val < n
  · exact Or.inl ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
  · have := a.isLt
    exact Or.inr ⟨⟨a.val - n, by omega⟩, Fin.ext (by rw [er_val]; simp only; omega)⟩

lemma el_ne_er (a : Fin n) (k : Fin m) : el h a ≠ er h k := fun e => by
  have := congrArg Fin.val e
  simp [el_val, er_val] at this
  have := a.isLt
  omega

lemma join_ext {y y' : Fin N → Bool} (h1 : ∀ a, y (el h a) = y' (el h a))
    (h2 : ∀ k, y (er h k) = y' (er h k)) : y = y' := by
  funext a
  rcases wire_cases h a with ⟨b, rfl⟩ | ⟨k, rfl⟩
  · exact h1 b
  · exact h2 k

lemma join_surj (y : Qubits N) : ∃ z x, y = join h z x :=
  ⟨fun a => y (el h a), fun k => y (er h k), join_ext h (fun a => by simp) (fun k => by simp)⟩

lemma update_join_el (z : Qubits n) (x : Qubits m) (a : Fin n) (b : Bool) :
    Function.update (join h z x) (el h a) b = join h (Function.update z a b) x := by
  refine join_ext h (fun a' => ?_) (fun k => ?_)
  · rw [join_el]
    by_cases e : a' = a
    · subst e; simp
    · rw [Function.update_of_ne (fun e' => e ((el h).injective e')), Function.update_of_ne e,
        join_el]
  · rw [join_er, Function.update_of_ne (Ne.symm (el_ne_er h a k)), join_er]

lemma update_join_er (z : Qubits n) (x : Qubits m) (k : Fin m) (b : Bool) :
    Function.update (join h z x) (er h k) b = join h z (Function.update x k b) := by
  refine join_ext h (fun a => ?_) (fun k' => ?_)
  · rw [join_el, Function.update_of_ne (el_ne_er h a k), join_el]
  · rw [join_er]
    by_cases e : k' = k
    · subst e; simp
    · rw [Function.update_of_ne (fun e' => e ((er h).injective e')), Function.update_of_ne e,
        join_er]

lemma sum_join {β : Type*} [AddCommMonoid β] (F : Qubits N → β) :
    ∑ y, F y = ∑ z : Qubits n, ∑ x : Qubits m, F (join h z x) := by
  subst h
  rw [sum_append (a := n) (b := m)]
  rfl

lemma fib {k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (v : Qubits N → ℂ) (z : Qubits n) (x : Qubits m) :
    (embedOp M (w.trans (el h)) *ᵥ v) (join h z x) =
      (embedOp M w *ᵥ fun z' => v (join h z' x)) z := by
  rw [embedOp_mulVec, embedOp_mulVec]
  have h1 : (join h z x) ∘ (w.trans (el h)) = z ∘ w := by
    funext a; exact join_el h z x (w a)
  have h2 : ∀ u : Qubits k, Function.extend (w.trans (el h)) u (join h z x) =
      join h (Function.extend w u z) x := by
    intro u
    refine join_ext h (fun a => ?_) (fun j => ?_)
    · rw [join_el]
      by_cases ha : a ∈ Set.range w
      · obtain ⟨b, rfl⟩ := ha
        rw [w.injective.extend_apply]
        exact (w.trans (el h)).injective.extend_apply u _ b
      · rw [Function.extend_apply' _ _ _ ha, Function.extend_apply', join_el]
        rintro ⟨b, hb⟩
        exact ha ⟨b, (el h).injective hb⟩
    · rw [join_er, Function.extend_apply', join_er]
      rintro ⟨b, hb⟩
      exact el_ne_er h (w b) j hb
  simp only [h1, h2]

end Join

/-! ## Oracle circuits -/

section Lift
variable {r : ℕ} {a : Fin r → ℕ} {n m N : ℕ} (h : n + m = N)

def liftStep : OracleStep smallGates a n → OracleStep smallGates a N
  | .gate g => .gate (shiftGate (el h) g)
  | .query k adj ctrl w hc => .query k adj (ctrl.map (el h)) (w.trans (el h)) (by
      intro d hd
      obtain ⟨c, hc', rfl⟩ := Option.map_eq_some_iff.1 hd
      rintro ⟨j, hj⟩
      exact hc c hc' ⟨j, (el h).injective hj⟩)

end Lift

lemma ounitary_append {r : ℕ} {a : Fin r → ℕ} {n : ℕ} (c d : OracleCircuit smallGates a n)
    (orc : (k : Fin r) → Matrix (Qubits (a k)) (Qubits (a k)) ℂ) :
    OracleCircuit.unitary (c ++ d) orc =
      OracleCircuit.unitary d orc * OracleCircuit.unitary c orc := by
  simp [OracleCircuit.unitary]

lemma ounitary_cons {r : ℕ} {a : Fin r → ℕ} {n : ℕ} (s : OracleStep smallGates a n)
    (c : OracleCircuit smallGates a n)
    (orc : (k : Fin r) → Matrix (Qubits (a k)) (Qubits (a k)) ℂ) :
    OracleCircuit.unitary (s :: c) orc = OracleCircuit.unitary c orc * s.mat orc := by
  simp [OracleCircuit.unitary]

lemma ounitary_gates {r : ℕ} {a : Fin r → ℕ} {n : ℕ} (c : QCircuit n)
    (orc : (k : Fin r) → Matrix (Qubits (a k)) (Qubits (a k)) ℂ) :
    OracleCircuit.unitary (c.map (OracleStep.gate (a := a))) orc = c.unitary := by
  unfold OracleCircuit.unitary Circuit.unitary
  rw [List.map_map]
  rfl

/-- The one-step form of `IsRespectful`. -/
def RStep {c L i : ℕ}
    (st : OracleStep smallGates (fun _ : Fin 1 => 1 + c + L) (OREIWires c L i)) : Prop :=
  match st with
  | .gate g => ∀ a, ∀ b : Fin c, g.wires a ≠ Fin.castAdd i (Fin.castAdd L (Fin.natAdd 1 b))
  | .query _ adj ctrl w _ => adj = false ∧ ctrl = none ∧ HEq w (oreWires c L i)

lemma isRespectful_iff {c L i : ℕ} (C : OREICircuit c L i) :
    IsRespectful C ↔ ∀ st ∈ C, RStep st := Iff.rfl

lemma ore_trans {c L i m : ℕ} (h : OREIWires c L i + m = OREIWires c L (i + m)) :
    (oreWires c L i).trans (el h) = oreWires c L (i + m) := by
  ext a; rfl

lemma RStep_lift {c L i m : ℕ} (h : OREIWires c L i + m = OREIWires c L (i + m))
    (st : OracleStep smallGates (fun _ : Fin 1 => 1 + c + L) (OREIWires c L i)) (hs : RStep st) :
    RStep (c := c) (L := L) (i := i + m) (liftStep h st) := by
  cases st with
  | gate g =>
    intro a b e
    exact hs a b (Fin.ext (by
      have := congrArg Fin.val e
      exact this))
  | query k adj ctrl w hc =>
    obtain ⟨h1, h2, h3⟩ := hs
    refine ⟨h1, by rw [h2]; rfl, heq_of_eq ?_⟩
    rw [eq_of_heq h3]
    exact ore_trans h

/-- The lifted circuit acts on the old register only. -/
lemma lift_op {c L i m : ℕ} (h : OREIWires c L i + m = OREIWires c L (i + m))
    (U : Matrix (Qubits (1 + c + L)) (Qubits (1 + c + L)) ℂ) (C : OREICircuit c L i)
    (hC : ∀ st ∈ C, RStep st) (v : Qubits (OREIWires c L (i + m)) → ℂ)
    (z : Qubits (OREIWires c L i)) (x : Qubits m) :
    (OREICircuit.op (c := c) (L := L) (i := i + m) (C.map (liftStep h)) U *ᵥ v) (join h z x) =
      (C.op U *ᵥ fun z' => v (join h z' x)) z := by
  unfold OREICircuit.op
  induction C generalizing v with
  | nil => simp [OracleCircuit.unitary]
  | cons st C ih =>
    have hst := hC st (by simp)
    rw [List.map_cons, ounitary_cons, ounitary_cons, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ih (fun s hs => hC s (by simp [hs]))]
    have key : (fun z' => (OracleStep.mat (fun _ => U) (liftStep h st) *ᵥ v) (join h z' x)) =
        OracleStep.mat (fun _ => U) st *ᵥ fun z' => v (join h z' x) := by
      funext z'
      cases st with
      | gate g => exact fib h g.gate.mat g.wires v z' x
      | query k adj ctrl w hc =>
        obtain ⟨_, h2, _⟩ := hst
        subst h2
        exact fib h (if adj then star U else U) w v z' x
    rw [key]

lemma op_unitary {c L i : ℕ} (U : Matrix (Qubits (1 + c + L)) (Qubits (1 + c + L)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits (1 + c + L)) ℂ) (C : OREICircuit c L i)
    (hC : ∀ st ∈ C, RStep st) :
    C.op U ∈ Matrix.unitaryGroup (Qubits (OREIWires c L i)) ℂ := by
  unfold OREICircuit.op OracleCircuit.unitary
  refine list_prod_mem (fun x hx => ?_)
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨st, hst, rfl⟩ := hx
  have h := hC st hst
  cases st with
  | gate g => exact embedOp_unitary g.mem.2 g.wires
  | query k adj ctrl w hc =>
    obtain ⟨h1, h2, _⟩ := h
    subst h1 h2
    exact embedOp_unitary hU w

lemma nsq_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) : nsq (U *ᵥ v) = nsq v := by
  rw [← norm_sq_toLp, ← norm_sq_toLp]
  exact congrArg (· ^ 2) (norm_act_unitary hU (WithLp.toLp 2 v))

/-! ## Reversible gadgets -/

section Gadgets
variable {N : ℕ}

lemma Acts_append {c d : QCircuit N} {f g : Qubits N → Qubits N} (hc : Acts c f) (hd : Acts d g) :
    Acts (c ++ d) (fun y => f (g y)) := by
  intro v
  rw [unitary_append, ← Matrix.mulVec_mulVec, hc, hd]

lemma Acts_nil : Acts ([] : QCircuit N) (fun y => y) := by
  intro v; rw [unitary_nil, Matrix.one_mulVec]

lemma Acts_congr {c : QCircuit N} {f g : Qubits N → Qubits N} (hc : Acts c f)
    (e : ∀ y, f y = g y) : Acts c g := by
  intro v
  rw [hc v]
  funext y
  rw [e]

def swapQ (a b : Fin N) (h : a ≠ b) : QCircuit N :=
  [cxApp a b h] ++ [cxApp b a h.symm] ++ [cxApp a b h]

lemma swapQ_acts (a b : Fin N) (h : a ≠ b) : Acts (swapQ a b h) (fun y => y ∘ Equiv.swap a b) := by
  refine Acts_congr (Acts_append (Acts_append (cxApp_xors a b h) (cxApp_xors b a h.symm))
    (cxApp_xors a b h)) (fun y => ?_)
  funext w
  have h' := h.symm
  by_cases ha : w = a
  · subst ha
    simp only [Function.comp, Equiv.swap_apply_left, Function.update_of_ne h,
      Function.update_self, Function.update_of_ne h']
    cases y w <;> cases y b <;> rfl
  · by_cases hb : w = b
    · subst hb
      simp only [Function.comp, Equiv.swap_apply_right, Function.update_of_ne h,
        Function.update_self, Function.update_of_ne h']
      cases y a <;> cases y w <;> rfl
    · simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne ha hb, Function.update_of_ne ha,
        Function.update_of_ne hb]

noncomputable def cswapQ (k a b : Fin N) (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b) : QCircuit N :=
  [cxApp b a hab.symm] ++ toffoli k a b hka hkb hab ++ [cxApp b a hab.symm]

lemma cswapQ_acts (k a b : Fin N) (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b) :
    Acts (cswapQ k a b hka hkb hab) (fun y => if y k then y ∘ Equiv.swap a b else y) := by
  refine Acts_congr (Acts_append (Acts_append (cxApp_xors b a hab.symm)
    (toffoli_xors k a b hka hkb hab)) (cxApp_xors b a hab.symm)) (fun y => ?_)
  funext w
  have hba := hab.symm
  by_cases ha : w = a
  · subst ha
    cases hk : y k
    all_goals
      simp only [Function.comp, Equiv.swap_apply_left, Function.update_of_ne hab,
        Function.update_self, Function.update_of_ne hba, Function.update_of_ne hka,
        Function.update_of_ne hkb, hk, if_true, if_false, Bool.false_eq_true]
      cases y w <;> cases y b <;> rfl
  · by_cases hb : w = b
    · subst hb
      cases hk : y k
      all_goals
        simp only [Function.comp, Equiv.swap_apply_right, Function.update_of_ne hab,
          Function.update_self, Function.update_of_ne hba, Function.update_of_ne hka,
          Function.update_of_ne hkb, hk, if_true, if_false, Bool.false_eq_true]
        cases y a <;> cases y w <;> rfl
    · cases hk : y k
      all_goals
        simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne ha hb, Function.update_of_ne ha,
          Function.update_of_ne hb, Function.update_of_ne hka,
          Function.update_of_ne hkb, hk, if_true, if_false, Bool.false_eq_true]

/-! ### Gates that stay off the coin wires -/

/-- Every gate of `q` only uses wires satisfying `P`. -/
def On (P : Fin N → Prop) (q : QCircuit N) : Prop := ∀ g ∈ q, ∀ a, P (g.wires a)

lemma On_append {P : Fin N → Prop} {c d : QCircuit N} (hc : On P c) (hd : On P d) :
    On P (c ++ d) := fun g hg => (List.mem_append.1 hg).elim (hc g) (hd g)

lemma On_nil {P : Fin N → Prop} : On P ([] : QCircuit N) := fun _ h => by simp at h

lemma On_cons {P : Fin N → Prop} {g : GateApp smallGates N} {c : QCircuit N}
    (hg : ∀ a, P (g.wires a)) (hc : On P c) : On P (g :: c) := fun g' h => by
  rcases List.mem_cons.1 h with rfl | h
  · exact hg
  · exact hc g' h

lemma on_x {P : Fin N → Prop} {t : Fin N} (ht : P t) : ∀ a, P ((xApp t).wires a) := fun _ => ht

lemma on_h {P : Fin N → Prop} {t : Fin N} (ht : P t) : ∀ a, P ((hApp t).wires a) := fun _ => ht

lemma on_wire2 {P : Fin N → Prop} {c t : Fin N} (h : c ≠ t) (hc : P c) (ht : P t) :
    ∀ a : Fin 2, P (wire2 c t h a) := fun a => by
  match a with
  | 0 => exact hc
  | 1 => exact ht

lemma on_swapQ {P : Fin N → Prop} {a b : Fin N} (h : a ≠ b) (ha : P a) (hb : P b) :
    On P (swapQ a b h) :=
  On_cons (on_wire2 h ha hb) (On_cons (on_wire2 h.symm hb ha) (On_cons (on_wire2 h ha hb) On_nil))

lemma on_toffoli {P : Fin N → Prop} {a b t : Fin N} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ha : P a) (hb : P b) (ht : P t) : On P (toffoli a b t hab hat hbt) :=
  On_cons (on_h ht) (On_cons (on_wire2 hbt hb ht) (On_cons (on_wire2 hab ha hb)
    (On_cons (on_wire2 hbt hb ht) (On_cons (on_wire2 hab ha hb)
      (On_cons (on_wire2 hat ha ht) (On_cons (on_h ht) On_nil))))))

lemma on_cswapQ {P : Fin N → Prop} {k a b : Fin N} (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b)
    (hk : P k) (ha : P a) (hb : P b) : On P (cswapQ k a b hka hkb hab) :=
  On_append (On_append (On_cons (on_wire2 hab.symm hb ha) On_nil)
    (on_toffoli hka hkb hab hk ha hb)) (On_cons (on_wire2 hab.symm hb ha) On_nil)

end Gadgets

/-! ## The layout of the new circuits -/

section Layout
variable (c L i : ℕ)

lemma hsize : OREIWires c L i + (i + 6) = OREIWires c L (i + (i + 6)) := Nat.add_assoc _ _ _

abbrev Big := OREIWires c L (i + (i + 6))

def oA : Fin (OREIWires c L i) := Fin.castAdd i (Fin.castAdd L (Fin.castAdd c 0))
def iA (j : Fin i) : Fin (OREIWires c L i) := Fin.natAdd (1 + c + L) j

def wO : Fin (Big c L i) := el (hsize c L i) (oA c L i)
def wI (j : Fin i) : Fin (Big c L i) := el (hsize c L i) (iA c L i j)

def kB : Fin (i + 6) := ⟨0, by omega⟩
def kO : Fin (i + 6) := ⟨1, by omega⟩
def kI (j : Fin i) : Fin (i + 6) := ⟨2 + j.val, by omega⟩
def kB' : Fin (i + 6) := ⟨2 + i, by omega⟩
def kK : Fin (i + 6) := ⟨3 + i, by omega⟩
def kT : Fin (i + 6) := ⟨4 + i, by omega⟩
def kW : Fin (i + 6) := ⟨5 + i, by omega⟩

abbrev X (k : Fin (i + 6)) : Fin (Big c L i) := er (hsize c L i) k

abbrev Idx := Fin 1 ⊕ Fin i

def cw : Idx i → Fin (Big c L i) := Sum.elim (fun _ => wO c L i) (wI c L i)
def rw' : Idx i → Fin (Big c L i) := Sum.elim (fun _ => X c L i (kO i)) (fun j => X c L i (kI i j))

@[simp] lemma oA_val : (oA c L i).val = 0 := rfl
@[simp] lemma iA_val (j : Fin i) : (iA c L i j).val = 1 + c + L + j.val := rfl
@[simp] lemma wO_val : (wO c L i).val = 0 := rfl
@[simp] lemma wI_val (j : Fin i) : (wI c L i j).val = 1 + c + L + j.val := rfl
@[simp] lemma X_val (k : Fin (i + 6)) : (X c L i k).val = 1 + c + L + i + k.val := rfl

/-- A wire outside the coin register. -/
def Off (w : Fin (Big c L i)) : Prop := w.val = 0 ∨ 1 + c ≤ w.val

lemma off_wO : Off c L i (wO c L i) := Or.inl rfl
lemma off_wI (j : Fin i) : Off c L i (wI c L i j) := Or.inr (by simp; omega)
lemma off_X (k : Fin (i + 6)) : Off c L i (X c L i k) := Or.inr (by simp; omega)
lemma off_cw (j : Idx i) : Off c L i (cw c L i j) := by
  cases j with
  | inl _ => exact off_wO c L i
  | inr j => exact off_wI c L i j
lemma off_rw (j : Idx i) : Off c L i (rw' c L i j) := by
  cases j <;> exact off_X c L i _

lemma ne_of_val {M : ℕ} {a b : Fin M} (h : a.val ≠ b.val) : a ≠ b := fun e => h (by rw [e])

lemma cw_inl (a : Fin 1) : (cw c L i (Sum.inl a)).val = 0 := rfl
lemma cw_inr (j : Fin i) : (cw c L i (Sum.inr j)).val = 1 + c + L + j.val := rfl
lemma rw_inl (a : Fin 1) : (rw' c L i (Sum.inl a)).val = 1 + c + L + i + 1 := rfl
lemma rw_inr (j : Fin i) : (rw' c L i (Sum.inr j)).val = 1 + c + L + i + (2 + j.val) := rfl

lemma cw_ne_X (j : Idx i) (k : Fin (i + 6)) : cw c L i j ≠ X c L i k := by
  refine ne_of_val ?_
  rw [X_val]
  rcases j with a | j
  · rw [cw_inl]; omega
  · rw [cw_inr]; have := j.isLt; omega

lemma cw_inj : Function.Injective (cw c L i) := by
  intro a b h
  have := congrArg Fin.val h
  rcases a with a | a <;> rcases b with b | b <;> simp only [cw_inl, cw_inr] at this
  · rw [Subsingleton.elim a b]
  · omega
  · omega
  · have e : a = b := Fin.ext (by omega)
    rw [e]

lemma rw_inj : Function.Injective (rw' c L i) := by
  intro a b h
  have := congrArg Fin.val h
  rcases a with a | a <;> rcases b with b | b <;> simp only [rw_inl, rw_inr] at this
  · rw [Subsingleton.elim a b]
  · omega
  · omega
  · have e : a = b := Fin.ext (by omega)
    rw [e]

lemma cw_ne_rw (a b : Idx i) : cw c L i a ≠ rw' c L i b := by
  cases b <;> exact cw_ne_X c L i a _

lemma rw_ne_X (j : Idx i) (k : Fin (i + 6)) (hk : k.val = 0 ∨ 2 + i ≤ k.val) :
    rw' c L i j ≠ X c L i k := by
  refine ne_of_val ?_
  rw [X_val]
  rcases j with a | j
  · rw [rw_inl]; omega
  · rw [rw_inr]; have := j.isLt; omega

lemma X_ne {k k' : Fin (i + 6)} (h : k.val ≠ k'.val) : X c L i k ≠ X c L i k' :=
  fun e => h (congrArg Fin.val ((er (hsize c L i)).injective e))

/-! ### The circuits -/

/-- Compute the outcome of the sample test into the wire `B`. -/
def flagSwap : QCircuit (Big c L i) :=
  swapQ (wO c L i) (X c L i (kB i)) (cw_ne_X c L i (Sum.inl 0) (kB i))

noncomputable def cswapJ (j : Idx i) : QCircuit (Big c L i) :=
  cswapQ (X c L i (kK i)) (cw c L i j) (rw' c L i j) (cw_ne_X c L i j (kK i)).symm
    (rw_ne_X c L i j (kK i) (Or.inr (by simp [kK]))).symm (cw_ne_rw c L i j j)

noncomputable def cswapL (l : List (Idx i)) : QCircuit (Big c L i) := l.flatMap (cswapJ c L i)

noncomputable def idxList : List (Idx i) := (Finset.univ : Finset (Idx i)).toList

noncomputable def swapTest : QCircuit (Big c L i) :=
  [hApp (X c L i (kK i))] ++ cswapL c L i (idxList i) ++ [hApp (X c L i (kK i))]

noncomputable def decide' : QCircuit (Big c L i) :=
  toffoli (X c L i (kB i)) (X c L i (kB' i)) (X c L i (kT i))
      (X_ne c L i (by simp only [kB, kB']; omega)) (X_ne c L i (by simp only [kB, kT]; omega))
      (X_ne c L i (by simp only [kB', kT]; omega)) ++
    toffoli (X c L i (kT i)) (X c L i (kK i)) (X c L i (kW i))
      (X_ne c L i (by simp only [kT, kK]; omega)) (X_ne c L i (by simp only [kT, kW]; omega))
      (X_ne c L i (by simp only [kK, kW]; omega)) ++
    [xApp (X c L i (kW i))]

lemma on_cswapL (l : List (Idx i)) : On (Off c L i) (cswapL c L i l) := by
  intro g hg
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hg
  exact on_cswapQ _ _ _ (off_X c L i _) (off_cw c L i j) (off_rw c L i j) g hj

lemma on_test : On (Off c L i) (swapTest c L i ++ decide' c L i) := by
  refine On_append (On_append (On_append ?_ (on_cswapL c L i _)) ?_)
    (On_append (On_append ?_ ?_) ?_)
  · exact On_cons (on_h (off_X c L i _)) On_nil
  · exact On_cons (on_h (off_X c L i _)) On_nil
  · exact on_toffoli _ _ _ (off_X c L i _) (off_X c L i _) (off_X c L i _)
  · exact on_toffoli _ _ _ (off_X c L i _) (off_X c L i _) (off_X c L i _)
  · exact On_cons (on_x (off_X c L i _)) On_nil

lemma on_flag : On (Off c L i) (flagSwap c L i) :=
  on_swapQ _ (off_wO c L i) (off_X c L i _)

def queryStep : OracleStep smallGates (fun _ : Fin 1 => 1 + c + L) (Big c L i) :=
  .query 0 false none (oreWires c L (i + (i + 6))) (fun _ h => by cases h)

/-- The distinguisher of the first case. -/
def circA (C : OREICircuit c L i) : OREICircuit c L (i + (i + 6)) :=
  C.map (liftStep (hsize c L i)) ++ (flagSwap c L i).map .gate ++ [queryStep c L i] ++
    (flagSwap c L i).map .gate

/-- The distinguisher of the second case. -/
noncomputable def circB (C : OREICircuit c L i) : OREICircuit c L (i + (i + 6)) :=
  circA c L i C ++ (swapTest c L i ++ decide' c L i).map .gate

lemma RStep_gates (q : QCircuit (Big c L i)) (hq : On (Off c L i) q) :
    ∀ st ∈ (q.map (OracleStep.gate (a := fun _ : Fin 1 => 1 + c + L))),
      RStep (c := c) (L := L) (i := i + (i + 6)) st := by
  intro st hst
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hst
  intro a b e
  have h1 := hq g hg a
  have h2 := congrArg Fin.val e
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h2
  have := b.isLt
  unfold Off at h1
  omega

lemma RStep_circA (C : OREICircuit c L i) (hC : ∀ st ∈ C, RStep st) :
    ∀ st ∈ circA c L i C, RStep st := by
  intro st hst
  unfold circA at hst
  simp only [List.mem_append, List.mem_singleton] at hst
  rcases hst with ((h | h) | h) | h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    exact RStep_lift _ s (hC s hs)
  · exact RStep_gates c L i _ (on_flag c L i) st h
  · subst h
    exact ⟨rfl, rfl, HEq.rfl⟩
  · exact RStep_gates c L i _ (on_flag c L i) st h

lemma RStep_circB (C : OREICircuit c L i) (hC : ∀ st ∈ C, RStep st) :
    ∀ st ∈ circB c L i C, RStep st := by
  intro st hst
  rcases List.mem_append.1 hst with h | h
  · exact RStep_circA c L i C hC st h
  · exact RStep_gates c L i _ (on_test c L i) st h

lemma length_cswapL (l : List (Idx i)) : (cswapL c L i l).length = 9 * l.length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have : (cswapJ c L i j).length = 9 := by simp [cswapJ, cswapQ, toffoli]
    unfold cswapL at *
    rw [List.flatMap_cons, List.length_append, ih, this, List.length_cons]
    omega

lemma length_circA (C : OREICircuit c L i) : (circA c L i C).length = C.length + 7 := by
  simp [circA, flagSwap, swapQ]

lemma length_circB (C : OREICircuit c L i) :
    (circB c L i C).length = C.length + 9 * (1 + i) + 24 := by
  have : (idxList i).length = 1 + i := by simp [idxList]
  simp [circB, length_circA, swapTest, decide', toffoli, length_cswapL, this]
  omega

/-! ### The auxiliary register -/

def xP (x : Qubits (i + 6)) : Qubits 1 × Qubits i := (fun _ => x (kO i), fun j => x (kI i j))

def xmk (b : Bool) (p : Qubits 1 × Qubits i) (b' k t w : Bool) : Qubits (i + 6) := fun a =>
  if a.val = 0 then b else if a.val = 1 then p.1 0
  else if h : a.val < 2 + i then
    if h2 : 2 ≤ a.val then p.2 ⟨a.val - 2, by omega⟩ else false
  else if a.val = 2 + i then b' else if a.val = 3 + i then k
  else if a.val = 4 + i then t else w

@[simp] lemma xmk_B (b p b' k t w) : xmk i b p b' k t w (kB i) = b := by simp [xmk, kB]
@[simp] lemma xmk_O (b p b' k t w) : xmk i b p b' k t w (kO i) = p.1 0 := by simp [xmk, kO]
@[simp] lemma xmk_I (b p b' k t w) (j : Fin i) : xmk i b p b' k t w (kI i j) = p.2 j := by
  have h1 : ¬ (2 + j.val = 1) := by omega
  simp [xmk, kI, h1]
@[simp] lemma xmk_B' (b p b' k t w) : xmk i b p b' k t w (kB' i) = b' := by
  have h1 : ¬ (2 + i = 1) := by omega
  simp [xmk, kB', h1]
@[simp] lemma xmk_K (b p b' k t w) : xmk i b p b' k t w (kK i) = k := by
  have h1 : ¬ (3 + i = 1) := by omega
  have h2 : ¬ (3 + i < 2 + i) := by omega
  have h3 : ¬ (3 + i = 2 + i) := by omega
  simp [xmk, kK, h1, h2, h3]
@[simp] lemma xmk_T (b p b' k t w) : xmk i b p b' k t w (kT i) = t := by
  have h1 : ¬ (4 + i = 1) := by omega
  have h2 : ¬ (4 + i < 2 + i) := by omega
  have h3 : ¬ (4 + i = 2 + i) := by omega
  have h4 : ¬ (4 + i = 3 + i) := by omega
  simp [xmk, kT, h1, h2, h3, h4]
@[simp] lemma xmk_W (b p b' k t w) : xmk i b p b' k t w (kW i) = w := by
  have h1 : ¬ (5 + i = 1) := by omega
  have h2 : ¬ (5 + i < 2 + i) := by omega
  have h3 : ¬ (5 + i = 2 + i) := by omega
  have h4 : ¬ (5 + i = 3 + i) := by omega
  have h5 : ¬ (5 + i = 4 + i) := by omega
  simp [xmk, kW, h1, h2, h3, h4, h5]

lemma k_cases (a : Fin (i + 6)) : a = kB i ∨ a = kO i ∨ (∃ j, a = kI i j) ∨ a = kB' i ∨
    a = kK i ∨ a = kT i ∨ a = kW i := by
  have := a.isLt
  simp only [Fin.ext_iff, kB, kO, kI, kB', kK, kT, kW]
  by_cases h : 2 ≤ a.val ∧ a.val < 2 + i
  · exact Or.inr (Or.inr (Or.inl ⟨⟨a.val - 2, by omega⟩, by simp; omega⟩))
  · have : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 + i ∨ a.val = 3 + i ∨ a.val = 4 + i ∨
        a.val = 5 + i := by omega
    rcases this with h | h | h | h | h | h <;> simp [h]

@[simp] lemma xP_xmk (b p b' k t w) : xP i (xmk i b p b' k t w) = p := by
  refine Prod.ext ?_ ?_
  · funext a; rw [Subsingleton.elim a 0]; simp [xP]
  · funext j; simp [xP]

def xEquiv : Bool × (Qubits 1 × Qubits i) × Bool × Bool × Bool × Bool ≃ Qubits (i + 6) where
  toFun q := xmk i q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2
  invFun x := (x (kB i), xP i x, x (kB' i), x (kK i), x (kT i), x (kW i))
  left_inv q := by simp
  right_inv x := by
    funext a
    rcases k_cases i a with rfl | rfl | ⟨j, rfl⟩ | rfl | rfl | rfl | rfl <;> simp [xP]

lemma sum_x {β : Type*} [AddCommMonoid β] (F : Qubits (i + 6) → β) :
    ∑ x, F x = ∑ b : Bool, ∑ p : Qubits 1 × Qubits i, ∑ b' : Bool, ∑ k : Bool, ∑ t : Bool,
      ∑ w : Bool, F (xmk i b p b' k t w) := by
  rw [← (xEquiv i).sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

/-! ### The swap of the two copies -/

noncomputable def perm : List (Idx i) → Equiv.Perm (Fin (Big c L i))
  | [] => 1
  | j :: l => perm l * Equiv.swap (cw c L i j) (rw' c L i j)

lemma perm_fix (l : List (Idx i)) (a : Fin (Big c L i))
    (h : ∀ j ∈ l, a ≠ cw c L i j ∧ a ≠ rw' c L i j) : perm c L i l a = a := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hj := h j (by simp)
    simp only [perm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
    exact ih fun j' hj' => h j' (by simp [hj'])

lemma perm_swap (l : List (Idx i)) (hl : l.Nodup) (j : Idx i) (hj : j ∈ l) :
    perm c L i l (cw c L i j) = rw' c L i j ∧ perm c L i l (rw' c L i j) = cw c L i j := by
  induction l with
  | nil => simp at hj
  | cons j0 l ih =>
    obtain ⟨h0, hl'⟩ := List.nodup_cons.1 hl
    simp only [perm, Equiv.Perm.mul_apply]
    by_cases e : j = j0
    · subst e
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      constructor
      · refine perm_fix c L i l _ fun j' hj' => ⟨(cw_ne_rw c L i j' j).symm, fun e => h0 ?_⟩
        rw [rw_inj c L i e]; exact hj'
      · refine perm_fix c L i l _ fun j' hj' => ⟨fun e => h0 ?_, cw_ne_rw c L i j j'⟩
        rw [cw_inj c L i e]; exact hj'
    · have hj' : j ∈ l := (List.mem_cons.1 hj).resolve_left e
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => e (cw_inj c L i h)) (cw_ne_rw c L i j j0),
        Equiv.swap_apply_of_ne_of_ne (cw_ne_rw c L i j0 j).symm (fun h => e (rw_inj c L i h))]
      exact ih hl' hj'

lemma perm_K (l : List (Idx i)) : perm c L i l (X c L i (kK i)) = X c L i (kK i) :=
  perm_fix c L i l _ fun j _ => ⟨(cw_ne_X c L i j _).symm,
    (rw_ne_X c L i j _ (Or.inr (by simp [kK]))).symm⟩

lemma cswapL_acts (l : List (Idx i)) :
    Acts (cswapL c L i l) (fun y => if y (X c L i (kK i)) then y ∘ perm c L i l else y) := by
  induction l with
  | nil =>
    refine Acts_congr Acts_nil (fun y => ?_)
    simp [perm]
  | cons j l ih =>
    have e : cswapL c L i (j :: l) = cswapJ c L i j ++ cswapL c L i l := by
      simp [cswapL]
    rw [e]
    refine Acts_congr (Acts_append (cswapQ_acts _ _ _ _ _ _) ih) (fun y => ?_)
    cases hk : y (X c L i (kK i))
    · simp [hk]
    · simp only [if_true, Function.comp, perm_K, hk]
      rfl

/-- The basis string with the two copies exchanged. -/
noncomputable def Sw (y : Qubits (Big c L i)) : Qubits (Big c L i) := y ∘ perm c L i (idxList i)

lemma Sw_apply (r : Qubits c) (e : Qubits L) (p p' : Qubits 1 × Qubits i) (b b' k t w : Bool) :
    Sw c L i (join (hsize c L i) (assemble p.1 r e p.2) (xmk i b p' b' k t w)) =
      join (hsize c L i) (assemble p'.1 r e p'.2) (xmk i b p b' k t w) := by
  have hn : (idxList i).Nodup := Finset.nodup_toList _
  have hm : ∀ j, j ∈ idxList i := fun j => by simp [idxList]
  have hs := fun j => perm_swap c L i _ hn j (hm j)
  have hfix : ∀ a : Fin (Big c L i), (∀ j, a ≠ cw c L i j) → (∀ j, a ≠ rw' c L i j) →
      perm c L i (idxList i) a = a := fun a h1 h2 =>
    perm_fix c L i _ a fun j _ => ⟨h1 j, h2 j⟩
  have vO : ∀ (o : Qubits 1) (x : Qubits i), assemble o r e x (oA c L i) = o 0 := fun o x => by
    simp only [assemble, oA, Fin.append_left]
  have vI : ∀ (o : Qubits 1) (x : Qubits i) (j : Fin i), assemble o r e x (iA c L i j) = x j :=
    fun o x j => by simp only [assemble, iA, Fin.append_right]
  refine join_ext (hsize c L i) (fun a => ?_) (fun k' => ?_)
  · unfold Sw
    rw [Function.comp_apply, join_el]
    induction a using Fin.addCases with
    | left s =>
      induction s using Fin.addCases with
      | left t' =>
        induction t' using Fin.addCases with
        | left o =>
          have : el (hsize c L i) (Fin.castAdd i (Fin.castAdd L (Fin.castAdd c o))) =
              cw c L i (Sum.inl 0) := by
            rw [Subsingleton.elim o 0]; rfl
          rw [this, (hs _).1]
          have e1 : (Fin.castAdd i (Fin.castAdd L (Fin.castAdd c o)) : Fin (OREIWires c L i)) =
              oA c L i := by rw [Subsingleton.elim o 0]; rfl
          rw [e1, vO]
          simp [rw']
        | right q =>
          have v1 : (el (hsize c L i) (Fin.castAdd i (Fin.castAdd L (Fin.natAdd 1 q)))).val =
              1 + q.val := by rw [el_val]; simp
          have := q.isLt
          rw [hfix, join_el]
          · simp only [assemble, Fin.append_left, Fin.append_right]
          · intro j
            refine ne_of_val ?_
            rw [v1]
            rcases j with j | j <;> simp [cw] <;> omega
          · intro j
            refine ne_of_val ?_
            rw [v1]
            rcases j with j | j <;> simp [rw'] <;> omega
      | right q =>
        have v1 : (el (hsize c L i) (Fin.castAdd i (Fin.natAdd (1 + c) q))).val =
            1 + c + q.val := by rw [el_val]; simp
        have := q.isLt
        rw [hfix, join_el]
        · simp only [assemble, Fin.append_left, Fin.append_right]
        · intro j
          refine ne_of_val ?_
          rw [v1]
          rcases j with j | j <;> simp [cw] <;> omega
        · intro j
          refine ne_of_val ?_
          rw [v1]
          rcases j with j | j <;> simp [rw'] <;> omega
    | right j =>
      have : el (hsize c L i) (Fin.natAdd (1 + c + L) j) = cw c L i (Sum.inr j) := rfl
      rw [this, (hs _).1]
      have e1 : (Fin.natAdd (1 + c + L) j : Fin (OREIWires c L i)) = iA c L i j := rfl
      rw [e1, vI]
      simp [rw']
  · unfold Sw
    rw [Function.comp_apply, join_er]
    have keep : (∀ j, X c L i k' ≠ rw' c L i j) →
        join (hsize c L i) (assemble p.1 r e p.2) (xmk i b p' b' k t w)
          (perm c L i (idxList i) (X c L i k')) = xmk i b p' b' k t w k' := by
      intro h
      rw [hfix _ (fun j => (cw_ne_X c L i j k').symm) h, join_er]
    rcases k_cases i k' with rfl | rfl | ⟨j, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [keep (fun j => (rw_ne_X c L i j _ (Or.inl rfl)).symm)]; simp
    · have : er (hsize c L i) (kO i) = rw' c L i (Sum.inl 0) := rfl
      rw [this, (hs _).2]
      simp [cw, wO, vO]
    · have : er (hsize c L i) (kI i j) = rw' c L i (Sum.inr j) := rfl
      rw [this, (hs _).2]
      simp [cw, wI, vI]
    · rw [keep (fun j => (rw_ne_X c L i j _ (Or.inr (by simp [kB']))).symm)]; simp
    · rw [keep (fun j => (rw_ne_X c L i j _ (Or.inr (by simp [kK]))).symm)]; simp
    · rw [keep (fun j => (rw_ne_X c L i j _ (Or.inr (by simp [kT]))).symm)]; simp
    · rw [keep (fun j => (rw_ne_X c L i j _ (Or.inr (by simp [kW]))).symm)]; simp

end Layout

end TightPQRepetition.Main.Dev.L43
end

section
set_option autoImplicit false

/-! Lemma 4.3: acceptance probabilities of the two oracle distinguishers and the reduction to
Lemma 4.1. The reference experiment of the SWAP test is supplied as quantum advice. -/

namespace TightPQRepetition.Main.Dev.L43

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Rev
open TightPQRepetition.Main.Dev.Prob TightPQRepetition.Main.Dev.Circ
open scoped ComplexConjugate ComplexOrder

/-! ## Registers -/

lemma assemble_slices {c L i : ℕ} (z : Qubits (OREIWires c L i)) :
    ∃ o r e x, z = assemble (c := c) (L := L) (i := i) o r e x := by
  obtain ⟨⟨s, x⟩, h⟩ := (Fin.appendEquiv (α := Bool) (1 + c + L) i).surjective z
  obtain ⟨o, r, e, hs⟩ := ore_surj (c := c) (L := L) s
  refine ⟨o, r, e, x, ?_⟩
  rw [← h, assemble_eq, ← hs]
  rfl

lemma join_assemble {c L i m : ℕ} (h : OREIWires c L i + m = OREIWires c L (i + m))
    (o : Qubits 1) (r : Qubits c) (e : Qubits L) (xI : Qubits i) (x : Qubits m) :
    join h (assemble o r e xI) x = assemble o r e (Fin.append xI x) := by
  funext a
  unfold join assemble
  rw [Fin.append_assoc]
  rfl

lemma update_assemble_O {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) (x : Qubits i)
    (b : Bool) :
    Function.update (assemble o r e x) (oA c L i) b = assemble (fun _ => b) r e x := by
  funext a
  induction a using Fin.addCases with
  | left s =>
    induction s using Fin.addCases with
    | left t =>
      induction t using Fin.addCases with
      | left t =>
        have : (Fin.castAdd i (Fin.castAdd L (Fin.castAdd c t)) : Fin (OREIWires c L i)) =
            oA c L i := by rw [Subsingleton.elim t 0]; rfl
        rw [this, Function.update_self]
        unfold oA assemble
        simp only [Fin.append_left]
      | right q =>
        rw [Function.update_of_ne (ne_of_val (by simp [oA]))]
        simp only [assemble, Fin.append_left, Fin.append_right]
    | right q =>
      rw [Function.update_of_ne (ne_of_val (by simp [oA]))]
      simp only [assemble, Fin.append_left, Fin.append_right]
  | right q =>
    rw [Function.update_of_ne (ne_of_val (by simp [oA]))]
    simp only [assemble, Fin.append_right]

lemma assemble_oA {c L i : ℕ} (o : Qubits 1) (r : Qubits c) (e : Qubits L) (x : Qubits i) :
    assemble o r e x (oA c L i) = o 0 := by
  simp only [assemble, oA, Fin.append_left]

lemma comp_swap {M : ℕ} (y : Qubits M) (a b : Fin M) (h : a ≠ b) :
    y ∘ Equiv.swap a b = Function.update (Function.update y a (y b)) b (y a) := by
  funext w
  by_cases hb : w = b
  · subst hb; simp
  · rw [Function.update_of_ne hb]
    by_cases ha : w = a
    · subst ha; simp
    · rw [Function.update_of_ne ha, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha hb]

lemma q1_const (o : Qubits 1) : (fun _ : Fin 1 => o 0) = o := by
  funext a; rw [Subsingleton.elim a 0]

/-- The flag swap exchanges the qubit `O` and the qubit `B`. -/
lemma flag_join (c L i : ℕ) (o : Qubits 1) (r : Qubits c) (e : Qubits L) (xI : Qubits i)
    (x : Qubits (i + 6)) :
    join (hsize c L i) (assemble o r e xI) x ∘ Equiv.swap (wO c L i) (X c L i (kB i)) =
      join (hsize c L i) (assemble (fun _ => x (kB i)) r e xI)
        (Function.update x (kB i) (o 0)) := by
  have hne : wO c L i ≠ X c L i (kB i) := cw_ne_X c L i (Sum.inl 0) (kB i)
  rw [comp_swap _ _ _ hne]
  unfold wO
  rw [join_er, join_el, assemble_oA, update_join_el, update_assemble_O, update_join_er]

/-! ## The two runs -/

section Run
variable (c L i : ℕ) (C : OREICircuit c L i) (φ : EuclideanSpace ℂ (Qubits i))

noncomputable def psi (f : Bits → Bits) : Qubits (OREIWires c L i) → ℂ :=
  WithLp.ofLp (oracleOutput c L i f C φ)

noncomputable def res (f : Bits → Bits) : Qubits 1 × Qubits i → ℂ :=
  uvec c L i f (psi c L i C φ f)

lemma psi_eq (f : Bits → Bits) :
    psi c L i C φ f = C.op (reflectionOracle c L f) *ᵥ WithLp.ofLp (oreiInput c L i f φ) := rfl

lemma nsq_state {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) (hv : IsState v) :
    nsq (WithLp.ofLp v) = 1 := by
  rw [← norm_sq_toLp]
  unfold IsState at hv
  simp [hv]

lemma nsq_input {f : Bits → Bits} (hf : Good c L f) (hφ : IsState φ) :
    nsq (WithLp.ofLp (oreiInput c L i f φ)) = 1 := by
  have h0 : nsq (WithLp.ofLp φ) = 1 := nsq_state φ hφ
  unfold nsq at h0 ⊢
  rw [sum_assemble]
  rw [Finset.sum_eq_single (fun _ => false)]
  · have : ∀ (r : Qubits c) (e : Qubits L) (x : Qubits i),
        Complex.normSq (WithLp.ofLp (oreiInput c L i f φ) (assemble (fun _ => false) r e x)) =
          Complex.normSq (amp c L f r e) * Complex.normSq (φ x) := by
      intro r e x
      simp [oreiInput]
    simp only [this, ← Finset.mul_sum, h0, mul_one]
    exact sum_amp hf
  · intro o _ ho
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun e _ =>
      Finset.sum_eq_zero fun x _ => ?_
    simp [oreiInput, ho]
  · simp

lemma nsq_psi {f : Bits → Bits} (hf : Good c L f) (hφ : IsState φ) (hC : ∀ st ∈ C, RStep st) :
    nsq (psi c L i C φ f) = 1 := by
  rw [psi_eq, nsq_unitary (op_unitary _ (refl_unitary hf) C hC), nsq_input c L i φ hf hφ]

lemma res_le {f : Bits → Bits} (hf : Good c L f) (hφ : IsState φ) (hC : ∀ st ∈ C, RStep st) :
    nsq (res c L i C φ f) ≤ 1 := by
  have h := nsq_split hf (psi c L i C φ f)
  rw [nsq_psi c L i C φ hf hφ hC] at h
  have := nsq_nonneg (psi c L i C φ f - sampleProj c L i f *ᵥ psi c L i C φ f)
  unfold res
  linarith

/-! ### The advice -/

noncomputable def chi0 (u0 : Qubits 1 × Qubits i → ℂ) (p : Qubits 1 × Qubits i) (b' : Bool) : ℂ :=
  if b' then u0 p else
    if p = (fun _ => false, fun _ => false) then (Real.sqrt (1 - nsq u0) : ℂ) else 0

noncomputable def chir (u0 : Qubits 1 × Qubits i → ℂ) (x : Qubits (i + 6)) : ℂ :=
  if x (kK i) = false ∧ x (kT i) = false ∧ x (kW i) = false then chi0 i u0 (xP i x) (x (kB' i))
  else 0

noncomputable def chi (u0 : Qubits 1 × Qubits i → ℂ) (x : Qubits (i + 6)) : ℂ :=
  if x (kB i) then 0 else chir i u0 x

lemma chir_xmk (u0 : Qubits 1 × Qubits i → ℂ) (b p b' k t w) :
    chir i u0 (xmk i b p b' k t w) =
      if k = false ∧ t = false ∧ w = false then chi0 i u0 p b' else 0 := by
  simp [chir]

lemma chir_update (u0 : Qubits 1 × Qubits i → ℂ) (x : Qubits (i + 6)) (b : Bool) :
    chir i u0 (Function.update x (kB i) b) = chir i u0 x := by
  have h : ∀ k : Fin (i + 6), k.val ≠ 0 → Function.update x (kB i) b k = x k := fun k hk =>
    Function.update_of_ne (ne_of_val hk) _ _
  have h1 : xP i (Function.update x (kB i) b) = xP i x := by
    unfold xP
    refine Prod.ext (funext fun _ => h (kO i) (by simp [kO]))
      (funext fun j => h (kI i j) (by simp [kI]))
  unfold chir
  rw [h1, h (kK i) (by simp [kK]), h (kT i) (by simp [kT]), h (kW i) (by simp [kW]),
    h (kB' i) (by simp [kB'])]

lemma sum_chi0 (u0 : Qubits 1 × Qubits i → ℂ) (hu : nsq u0 ≤ 1) :
    ∑ p, ∑ b' : Bool, Complex.normSq (chi0 i u0 p b') = 1 := by
  have h : ∀ p, ∑ b' : Bool, Complex.normSq (chi0 i u0 p b') =
      Complex.normSq (u0 p) +
        if p = (fun _ => false, fun _ => false) then 1 - nsq u0 else 0 := by
    intro p
    rw [Fintype.sum_bool]
    unfold chi0
    simp only [if_true, if_false, Bool.false_eq_true]
    congr 1
    split_ifs
    · rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith)]
    · simp
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold nsq
  ring

/-- The mass of the auxiliary register with the flag `B` equal to `b0`. -/
lemma sum_chir (u0 : Qubits 1 × Qubits i → ℂ) (hu : nsq u0 ≤ 1) (b0 : Bool) :
    ∑ x, (if x (kB i) = b0 then Complex.normSq (chir i u0 x) else 0) = 1 := by
  rw [sum_x]
  simp only [xmk_B, chir_xmk]
  rw [Finset.sum_eq_single b0]
  · refine Eq.trans (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b' _ => ?_)
      (sum_chi0 i u0 hu)
    simp [Fintype.sum_bool]
  · intro b _ hb
    simp [hb]
  · simp

lemma nsq_chi (u0 : Qubits 1 × Qubits i → ℂ) (hu : nsq u0 ≤ 1) : nsq (chi i u0) = 1 := by
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (sum_chir i u0 hu false)
  unfold chi
  cases x (kB i) <;> simp

noncomputable def adv (u0 : Qubits 1 × Qubits i → ℂ) :
    EuclideanSpace ℂ (Qubits (i + (i + 6))) :=
  WithLp.toLp 2 fun w =>
    φ (fun a => w (Fin.castAdd (i + 6) a)) * chi i u0 (fun k => w (Fin.natAdd i k))

lemma adv_state (u0 : Qubits 1 × Qubits i → ℂ) (hu : nsq u0 ≤ 1) (hφ : IsState φ) :
    IsState (adv i φ u0) := by
  have h : ‖adv i φ u0‖ ^ 2 = 1 := by
    unfold adv
    rw [norm_sq_toLp]
    unfold nsq
    rw [sum_append (a := i) (b := i + 6)]
    simp only [Fin.append_left, Fin.append_right, Complex.normSq_mul, ← Finset.mul_sum]
    have h1 : ∑ x, Complex.normSq (chi i u0 x) = 1 := nsq_chi i u0 hu
    have h2 : ∑ x, Complex.normSq (φ x) = 1 := nsq_state φ hφ
    simp only [h1, mul_one, h2]
  unfold IsState
  have := norm_nonneg (adv i φ u0)
  exact (sq_eq_sq₀ this zero_le_one).1 (by rw [h, one_pow])

noncomputable def input' (u0 : Qubits 1 × Qubits i → ℂ) (f : Bits → Bits) :
    Qubits (Big c L i) → ℂ :=
  WithLp.ofLp (oreiInput c L (i + (i + 6)) f (adv i φ u0))

lemma input_join (u0 : Qubits 1 × Qubits i → ℂ) (f : Bits → Bits)
    (z : Qubits (OREIWires c L i)) (x : Qubits (i + 6)) :
    input' c L i φ u0 f (join (hsize c L i) z x) =
      WithLp.ofLp (oreiInput c L i f φ) z * chi i u0 x := by
  obtain ⟨o, r, e, xI, rfl⟩ := assemble_slices z
  rw [join_assemble]
  unfold input' oreiInput adv
  simp only [sliceO_assemble, sliceR_assemble, sliceE_assemble, sliceI_assemble,
    Fin.append_left, Fin.append_right]
  split_ifs
  · rw [mul_assoc]
  · rw [zero_mul]

/-- The state after the first distinguisher. -/
noncomputable def v2 (u0 : Qubits 1 × Qubits i → ℂ) (f : Bits → Bits) :
    Qubits (Big c L i) → ℂ :=
  OREICircuit.op (c := c) (L := L) (i := i + (i + 6)) (circA c L i C) (reflectionOracle c L f) *ᵥ
    input' c L i φ u0 f

lemma v2_apply (hC : ∀ st ∈ C, RStep st) (u0 : Qubits 1 × Qubits i → ℂ) (f : Bits → Bits)
    (o : Qubits 1) (r : Qubits c) (e : Qubits L) (xI : Qubits i) (x : Qubits (i + 6)) :
    v2 c L i C φ u0 f (join (hsize c L i) (assemble o r e xI) x) =
      chir i u0 x *
        (if x (kB i) then amp c L f r e * res c L i C φ f (o, xI)
          else psi c L i C φ f (assemble o r e xI) -
            amp c L f r e * res c L i C φ f (o, xI)) := by
  set U := reflectionOracle c L f with hU
  set v1 := OREICircuit.op (c := c) (L := L) (i := i + (i + 6)) (C.map (liftStep (hsize c L i))) U *ᵥ
    input' c L i φ u0 f with hv1
  have h1 : ∀ z x, v1 (join (hsize c L i) z x) = psi c L i C φ f z * chi i u0 x := by
    intro z x
    rw [hv1, lift_op (hsize c L i) U C hC]
    have : (fun z' => input' c L i φ u0 f (join (hsize c L i) z' x)) =
        chi i u0 x • WithLp.ofLp (oreiInput c L i f φ) := by
      funext z'
      rw [input_join, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm, psi_eq, hU]
  have hF : ∀ v : Qubits (Big c L i) → ℂ, Circuit.unitary (flagSwap c L i) *ᵥ v =
      fun y => v (y ∘ Equiv.swap (wO c L i) (X c L i (kB i))) :=
    fun v => swapQ_acts _ _ _ v
  set Q := embedOp U (oreWires c L (i + (i + 6))) with hQ
  set w1 : Qubits (Big c L i) → ℂ :=
    fun y => v1 (y ∘ Equiv.swap (wO c L i) (X c L i (kB i))) with hw1
  have h2 : v2 c L i C φ u0 f = fun y => (Q *ᵥ w1) (y ∘ Equiv.swap (wO c L i) (X c L i (kB i))) := by
    have hq : OracleStep.mat (fun _ : Fin 1 => U) (queryStep c L i) = Q := rfl
    have hgates : ∀ q : QCircuit (Big c L i), OracleCircuit.unitary
        (q.map (OracleStep.gate (a := fun _ : Fin 1 => 1 + c + L))) (fun _ => U) =
          Circuit.unitary q := fun q => ounitary_gates q _
    unfold v2 circA OREICircuit.op
    rw [ounitary_append, ounitary_append, ounitary_append, hgates, ounitary_cons, hq]
    have : OracleCircuit.unitary ([] : OracleCircuit smallGates (fun _ : Fin 1 => 1 + c + L)
        (Big c L i)) (fun _ => U) = 1 := rfl
    rw [this, one_mul]
    simp only [← Matrix.mulVec_mulVec]
    rw [hF, ← hU]
    rw [show OracleCircuit.unitary (C.map (liftStep (hsize c L i))) (fun _ => U) *ᵥ
        input' c L i φ u0 f = v1 from rfl, hF]
  rw [h2]
  simp only
  rw [flag_join]
  set b := x (kB i) with hb
  set x' := Function.update x (kB i) (o 0) with hx'
  have hw : ∀ (b0 : Bool) (r' : Qubits c) (e' : Qubits L),
      w1 (assemble (fun _ => b0) r' e' (Fin.append xI x')) =
        (if b0 then 0 else chir i u0 x) * psi c L i C φ f (assemble o r' e' xI) := by
    intro b0 r' e'
    rw [← join_assemble (hsize c L i), hw1]
    simp only
    rw [flag_join, h1]
    have e1 : x' (kB i) = o 0 := by rw [hx', Function.update_self]
    rw [e1, q1_const, hx', Function.update_idem]
    unfold chi
    rw [Function.update_self, chir_update, mul_comm]
  have hu : ∀ b0 : Bool, uvec c L (i + (i + 6)) f w1 (fun _ => b0, Fin.append xI x') =
      (if b0 then 0 else chir i u0 x) * res c L i C φ f (o, xI) := by
    intro b0
    unfold res uvec
    simp only [hw]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e' _ => by ring
  have hneg : neg1 (fun _ => b) = fun _ => !b := rfl
  rw [join_assemble, hQ, hU, query_apply, hneg, hu, hu, hw]
  cases b <;> simp <;> ring

lemma nsq_v2 (hC : ∀ st ∈ C, RStep st) (u0 : Qubits 1 × Qubits i → ℂ) (hu : nsq u0 ≤ 1)
    {f : Bits → Bits} (hf : Good c L f) (hφ : IsState φ) : nsq (v2 c L i C φ u0 f) = 1 := by
  unfold v2
  rw [nsq_unitary (op_unitary (i := i + (i + 6)) _ (refl_unitary hf) _ (RStep_circA c L i C hC))]
  exact nsq_input c L (i + (i + 6)) (adv i φ u0) hf (adv_state i φ u0 hu hφ)

lemma accept_eq {M : ℕ} (w : Fin M) (v : EuclideanSpace ℂ (Qubits M)) :
    ‖act (outcomeProj [w] [true]) v‖ ^ 2 =
      ∑ y, if y w = true then Complex.normSq (v y) else 0 := by
  unfold act
  rw [norm_sq_toLp]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold outcomeProj
  rw [Matrix.mulVec_diagonal]
  cases h : y w <;> simp [h]

lemma sum_big (F : Qubits (Big c L i) → ℝ) :
    ∑ y, F y = ∑ p : Qubits 1 × Qubits i, ∑ r : Qubits c, ∑ e : Qubits L, ∑ x : Qubits (i + 6),
      F (join (hsize c L i) (assemble p.1 r e p.2) x) := by
  rw [sum_join (hsize c L i), sum_assemble']

/-- The first distinguisher accepts with the success probability of the sample test. -/
lemma acceptA (hC : ∀ st ∈ C, RStep st) (u0 : Qubits 1 × Qubits i → ℂ) (hu : nsq u0 ≤ 1)
    {f : Bits → Bits} (hf : Good c L f) :
    oracleAccept c L (i + (i + 6)) f (circA c L i C) (X c L i (kB i)) (adv i φ u0) =
      nsq (res c L i C φ f) := by
  unfold oracleAccept
  rw [accept_eq]
  change ∑ y : Qubits (Big c L i), (if y (X c L i (kB i)) = true then
    Complex.normSq (v2 c L i C φ u0 f y) else 0) = _
  rw [sum_big]
  have h : ∀ (p : Qubits 1 × Qubits i) (r : Qubits c) (e : Qubits L) (x : Qubits (i + 6)),
      (if join (hsize c L i) (assemble p.1 r e p.2) x (X c L i (kB i)) = true then
        Complex.normSq (v2 c L i C φ u0 f (join (hsize c L i) (assemble p.1 r e p.2) x)) else 0) =
      (if x (kB i) = true then Complex.normSq (chir i u0 x) else 0) *
        Complex.normSq (amp c L f r e * res c L i C φ f p) := by
    intro p r e x
    rw [join_er, v2_apply c L i C φ hC]
    cases hb : x (kB i)
    · simp
    · simp only [if_true, Complex.normSq_mul, Prod.mk.eta]
  simp only [h, ← Finset.sum_mul, sum_chir i u0 hu true, one_mul]
  unfold nsq
  refine Finset.sum_congr rfl fun p _ => ?_
  exact sum_amp_mul hf _

/-! ### The SWAP test -/

lemma swapTest_apply (v : Qubits (Big c L i) → ℂ)
    (hv : ∀ y, y (X c L i (kK i)) = true → v y = 0) (y : Qubits (Big c L i)) :
    (Circuit.unitary (swapTest c L i) *ᵥ v) y =
      (1 / 2) * (v (Function.update y (X c L i (kK i)) false) +
        (if y (X c L i (kK i)) then -1 else 1) *
          v (Sw c L i (Function.update y (X c L i (kK i)) false))) := by
  set K := X c L i (kK i) with hK
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hs
  have hs2 : s * s = 1 / 2 := by
    rw [hs, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have had0 : ∀ a : Bool, QAlgorithms.hadamard a false = s := fun a => by
    simp [QAlgorithms.hadamard, hs]
  have had1 : ∀ a : Bool, QAlgorithms.hadamard a true = if a then -s else s := fun a => by
    cases a <;> simp [QAlgorithms.hadamard, hs]
  set H := embedOp (hApp K).gate.mat (hApp K).wires with hH
  have hHm : ∀ (w : Qubits (Big c L i) → ℂ) y, (H *ᵥ w) y =
      ∑ b : Bool, QAlgorithms.hadamard (y K) b * w (Function.update y K b) :=
    fun w y => hApp_mulVec K w y
  have hHv : ∀ y, (H *ᵥ v) y = s * v (Function.update y K false) := by
    intro y
    rw [hHm, Fintype.sum_bool, hv _ (Function.update_self _ _ _), mul_zero, zero_add, had0]
  have hu : Circuit.unitary (swapTest c L i) =
      H * Circuit.unitary (cswapL c L i (idxList i)) * H := by
    unfold swapTest
    rw [unitary_append, unitary_append, unitary_cons, unitary_nil, one_mul, ← hK, ← hH,
      mul_assoc]
  have hperm : perm c L i (idxList i) K = K := perm_K c L i _
  have hSwK : ∀ y, Sw c L i y K = y K := fun y => by
    unfold Sw; rw [Function.comp_apply, hperm]
  have hSwu : ∀ (y : Qubits (Big c L i)) b,
      Sw c L i (Function.update y K b) = Function.update (Sw c L i y) K b := by
    intro y b
    have hsymm : (perm c L i (idxList i)).symm K = K := by
      rw [Equiv.symm_apply_eq, hperm]
    unfold Sw
    rw [Function.update_comp_equiv, hsymm]
  have hC : ∀ y, (Circuit.unitary (cswapL c L i (idxList i)) *ᵥ (H *ᵥ v)) y =
      s * v (Function.update (if y K then Sw c L i y else y) K false) := by
    intro y
    rw [cswapL_acts c L i (idxList i) (H *ᵥ v)]
    exact hHv _
  rw [hu, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHm, Fintype.sum_bool, had0, had1,
    hC, hC]
  simp only [Function.update_self, if_true, if_false, Bool.false_eq_true, Function.update_idem]
  have e1 : Function.update (Sw c L i (Function.update y K true)) K false =
      Sw c L i (Function.update y K false) := by
    rw [hSwu, Function.update_idem, hSwu]
  rw [e1]
  cases y K
  · simp only [if_false, Bool.false_eq_true]
    linear_combination (v (Function.update y K false) +
      v (Sw c L i (Function.update y K false))) * hs2
  · simp only [if_true]
    linear_combination (v (Function.update y K false) -
      v (Sw c L i (Function.update y K false))) * hs2

def g1 (y : Qubits (Big c L i)) : Qubits (Big c L i) :=
  Function.update y (X c L i (kT i))
    (xor (y (X c L i (kT i))) (y (X c L i (kB i)) && y (X c L i (kB' i))))

def g2 (y : Qubits (Big c L i)) : Qubits (Big c L i) :=
  Function.update y (X c L i (kW i))
    (xor (y (X c L i (kW i))) (y (X c L i (kT i)) && y (X c L i (kK i))))

def g3 (y : Qubits (Big c L i)) : Qubits (Big c L i) :=
  Function.update y (X c L i (kW i)) (xor (y (X c L i (kW i))) true)

lemma decide_acts : Acts (decide' c L i) (fun y => g1 c L i (g2 c L i (g3 c L i y))) :=
  Acts_congr (Acts_append (Acts_append
    (toffoli_xors (X c L i (kB i)) (X c L i (kB' i)) (X c L i (kT i)) _ _ _)
    (toffoli_xors (X c L i (kT i)) (X c L i (kK i)) (X c L i (kW i)) _ _ _))
    (xApp_xors (X c L i (kW i)))) (fun _ => rfl)

lemma upd_inv {M : ℕ} (t : Fin M) (h : Qubits M → Bool)
    (hh : ∀ y b, h (Function.update y t b) = h y) :
    Function.Involutive (fun y : Qubits M => Function.update y t (xor (y t) (h y))) := by
  intro y
  simp only [Function.update_self, hh, Function.update_idem]
  have : xor (xor (y t) (h y)) (h y) = y t := by cases y t <;> cases h y <;> rfl
  rw [this, Function.update_eq_self]

lemma g1_inv : Function.Involutive (g1 c L i) :=
  upd_inv (X c L i (kT i)) (fun y => y (X c L i (kB i)) && y (X c L i (kB' i))) (fun y b => by
    have h1 : X c L i (kB i) ≠ X c L i (kT i) := X_ne c L i (by simp only [kB, kT]; omega)
    have h2 : X c L i (kB' i) ≠ X c L i (kT i) := X_ne c L i (by simp only [kB', kT]; omega)
    simp only [Function.update_of_ne h1, Function.update_of_ne h2])

lemma g2_inv : Function.Involutive (g2 c L i) :=
  upd_inv (X c L i (kW i)) (fun y => y (X c L i (kT i)) && y (X c L i (kK i))) (fun y b => by
    have h1 : X c L i (kT i) ≠ X c L i (kW i) := X_ne c L i (by simp only [kT, kW]; omega)
    have h2 : X c L i (kK i) ≠ X c L i (kW i) := X_ne c L i (by simp only [kK, kW]; omega)
    simp only [Function.update_of_ne h1, Function.update_of_ne h2])

lemma g3_inv : Function.Involutive (g3 c L i) :=
  upd_inv (X c L i (kW i)) (fun _ => true) (fun _ _ => rfl)

lemma ginv_W (y : Qubits (Big c L i)) :
    g3 c L i (g2 c L i (g1 c L i y)) (X c L i (kW i)) =
      !(xor (y (X c L i (kW i))) (xor (y (X c L i (kT i)))
        (y (X c L i (kB i)) && y (X c L i (kB' i))) && y (X c L i (kK i)))) := by
  have h1 : X c L i (kW i) ≠ X c L i (kT i) := X_ne c L i (by simp only [kW, kT]; omega)
  have h2 : X c L i (kK i) ≠ X c L i (kT i) := X_ne c L i (by simp only [kK, kT]; omega)
  simp only [g3, g2, g1, Function.update_self, Function.update_of_ne h1,
    Function.update_of_ne h2, Bool.xor_true]

noncomputable def v3 (u0 : Qubits 1 × Qubits i → ℂ) (f : Bits → Bits) :
    Qubits (Big c L i) → ℂ :=
  Circuit.unitary (swapTest c L i) *ᵥ v2 c L i C φ u0 f

lemma v2_K (hC : ∀ st ∈ C, RStep st) (u0 : Qubits 1 × Qubits i → ℂ) (f : Bits → Bits)
    (y : Qubits (Big c L i)) (hy : y (X c L i (kK i)) = true) : v2 c L i C φ u0 f y = 0 := by
  obtain ⟨z, x, rfl⟩ := join_surj (hsize c L i) y
  obtain ⟨o, r, e, xI, rfl⟩ := assemble_slices z
  rw [join_er] at hy
  rw [v2_apply c L i C φ hC]
  have : chir i u0 x = 0 := if_neg (fun h => by rw [h.1] at hy; exact Bool.noConfusion hy)
  rw [this, zero_mul]

lemma v3_apply (hC : ∀ st ∈ C, RStep st) (u0 : Qubits 1 × Qubits i → ℂ) (f : Bits → Bits)
    (p p' : Qubits 1 × Qubits i) (r : Qubits c) (e : Qubits L) (b b' k t w : Bool) :
    v3 c L i C φ u0 f (join (hsize c L i) (assemble p.1 r e p.2) (xmk i b p' b' k t w)) =
      (1 / 2) * (v2 c L i C φ u0 f
          (join (hsize c L i) (assemble p.1 r e p.2) (xmk i b p' b' false t w)) +
        (if k then -1 else 1) * v2 c L i C φ u0 f
          (join (hsize c L i) (assemble p'.1 r e p'.2) (xmk i b p b' false t w))) := by
  have hupd : Function.update (xmk i b p' b' k t w) (kK i) false = xmk i b p' b' false t w := by
    funext a
    rcases k_cases i a with rfl | rfl | ⟨j, rfl⟩ | rfl | rfl | rfl | rfl
    all_goals first
      | (rw [Function.update_self, xmk_K])
      | (rw [Function.update_of_ne (ne_of_val (by simp only [kB, kO, kI, kB', kK, kT, kW]; omega))]
         simp)
  unfold v3
  rw [swapTest_apply c L i _ (v2_K c L i C φ hC u0 f)]
  unfold X
  rw [join_er, update_join_er, hupd, xmk_K, Sw_apply]

/-- The weight on which the second distinguisher rejects. -/
lemma rejectB (hC : ∀ st ∈ C, RStep st) (u0 : Qubits 1 × Qubits i → ℂ) {f : Bits → Bits}
    (hf : Good c L f) :
    ∑ y : Qubits (Big c L i),
      (if g3 c L i (g2 c L i (g1 c L i y)) (X c L i (kW i)) = false then
        Complex.normSq (v3 c L i C φ u0 f y) else 0) =
      (1 / 2) * (nsq u0 * nsq (res c L i C φ f) -
        Complex.normSq (ip u0 (res c L i C φ f))) := by
  rw [sum_big]
  set u := res c L i C φ f with hu
  have h : ∀ (p : Qubits 1 × Qubits i) (r : Qubits c) (e : Qubits L),
      (∑ x : Qubits (i + 6),
        (if g3 c L i (g2 c L i (g1 c L i (join (hsize c L i) (assemble p.1 r e p.2) x)))
            (X c L i (kW i)) = false then
          Complex.normSq (v3 c L i C φ u0 f (join (hsize c L i) (assemble p.1 r e p.2) x))
          else 0)) =
      ∑ p', (1 / 4) * Complex.normSq (amp c L f r e * (u0 p' * u p - u0 p * u p')) := by
    intro p r e
    rw [sum_x]
    have term : ∀ (b : Bool) (p' : Qubits 1 × Qubits i) (b' k t w : Bool),
        (if g3 c L i (g2 c L i (g1 c L i
            (join (hsize c L i) (assemble p.1 r e p.2) (xmk i b p' b' k t w))))
            (X c L i (kW i)) = false then
          Complex.normSq (v3 c L i C φ u0 f
            (join (hsize c L i) (assemble p.1 r e p.2) (xmk i b p' b' k t w))) else 0) =
        if b = true then (if b' = true then (if k = true then (if t = false then
          (if w = false then
            (1 / 4) * Complex.normSq (amp c L f r e * (u0 p' * u p - u0 p * u p'))
          else 0) else 0) else 0) else 0) else 0 := by
      intro b p' b' k t w
      rw [ginv_W]
      unfold X
      simp only [join_er, xmk_B, xmk_B', xmk_K, xmk_T, xmk_W]
      rw [v3_apply c L i C φ hC]
      by_cases htw : t = false ∧ w = false
      · obtain ⟨rfl, rfl⟩ := htw
        cases b <;> cases b' <;> cases k <;>
          simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_bne,
            Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, if_true,
            if_false, Bool.bne_false]
        rw [v2_apply c L i C φ hC, v2_apply c L i C φ hC]
        simp only [xmk_B, chir_xmk, chi0, and_self, if_true, Prod.mk.eta, ← hu]
        have e1 : (1 / 2 : ℂ) * (u0 p' * (amp c L f r e * u p) +
            -1 * (u0 p * (amp c L f r e * u p'))) =
            (1 / 2) * (amp c L f r e * (u0 p' * u p - u0 p * u p')) := by ring
        have e2 : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
          rw [map_div₀, map_one]
          norm_num [Complex.normSq_ofNat]
        rw [e1, Complex.normSq_mul, e2]
      · have z : ∀ (q q' : Qubits 1 × Qubits i), v2 c L i C φ u0 f
            (join (hsize c L i) (assemble q.1 r e q.2) (xmk i b q' b' false t w)) = 0 := by
          intro q q'
          rw [v2_apply c L i C φ hC, chir_xmk, if_neg (fun h => htw h.2), zero_mul]
        rw [z, z]
        have : ¬ (t = false ∧ w = false) := htw
        cases t <;> cases w <;> simp at this ⊢
    simp only [term]
    simp [Fintype.sum_bool]
  simp only [h]
  have h' : ∀ p p' : Qubits 1 × Qubits i, ∑ r : Qubits c, ∑ e : Qubits L,
      (1 / 4 : ℝ) * Complex.normSq (amp c L f r e * (u0 p' * u p - u0 p * u p')) =
      (1 / 4) * Complex.normSq (u0 p' * u p - u0 p * u p') := by
    intro p p'
    simp only [← Finset.mul_sum]
    rw [sum_amp_mul hf]
  have swap : ∀ p : Qubits 1 × Qubits i, ∑ r : Qubits c, ∑ e : Qubits L,
      ∑ p' : Qubits 1 × Qubits i,
        (1 / 4 : ℝ) * Complex.normSq (amp c L f r e * (u0 p' * u p - u0 p * u p')) =
      ∑ p', (1 / 4) * Complex.normSq (u0 p' * u p - u0 p * u p') := by
    intro p
    refine Eq.trans (Finset.sum_congr rfl fun r _ => Finset.sum_comm) ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p' _ => h' p p'
  rw [Finset.sum_congr rfl fun p _ => swap p]
  simp only [← Finset.mul_sum]
  rw [lagrange u0 u]
  ring

/-- The acceptance probability of the second distinguisher. -/
lemma acceptB (hC : ∀ st ∈ C, RStep st) (u0 : Qubits 1 × Qubits i → ℂ) (hu : nsq u0 ≤ 1)
    {f : Bits → Bits} (hf : Good c L f) (hφ : IsState φ) :
    oracleAccept c L (i + (i + 6)) f (circB c L i C) (X c L i (kW i)) (adv i φ u0) =
      1 - (1 / 2) * (nsq u0 * nsq (res c L i C φ f) -
        Complex.normSq (ip u0 (res c L i C φ f))) := by
  set D := Circuit.unitary (decide' c L i) with hD
  set v4 := D *ᵥ v3 c L i C φ u0 f with hv4
  have hout : WithLp.ofLp (oracleOutput c L (i + (i + 6)) f (circB c L i C) (adv i φ u0)) = v4 := by
    have : OREICircuit.op (c := c) (L := L) (i := i + (i + 6)) (circB c L i C)
        (reflectionOracle c L f) =
        D * Circuit.unitary (swapTest c L i) *
          OREICircuit.op (c := c) (L := L) (i := i + (i + 6)) (circA c L i C)
            (reflectionOracle c L f) := by
      unfold circB OREICircuit.op
      rw [ounitary_append, ounitary_gates, unitary_append]
    change OREICircuit.op (c := c) (L := L) (i := i + (i + 6)) (circB c L i C)
      (reflectionOracle c L f) *ᵥ input' c L i φ u0 f = v4
    rw [this, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have h4 : nsq v4 = 1 := by
    rw [hv4, hD, nsq_unitary (circuit_unitary _), v3, nsq_unitary (circuit_unitary _),
      nsq_v2 c L i C φ hC u0 hu hf hφ]
  unfold oracleAccept
  rw [accept_eq]
  change ∑ y : Qubits (Big c L i), (if y (X c L i (kW i)) = true then
    Complex.normSq (WithLp.ofLp (oracleOutput c L (i + (i + 6)) f (circB c L i C)
      (adv i φ u0)) y) else 0) = _
  rw [hout]
  have split : ∑ y : Qubits (Big c L i), (if y (X c L i (kW i)) = true then
      Complex.normSq (v4 y) else 0) =
      1 - ∑ y : Qubits (Big c L i), (if y (X c L i (kW i)) = false then
        Complex.normSq (v4 y) else 0) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← h4]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases y (X c L i (kW i)) <;> simp
  rw [split, ← rejectB c L i C φ hC u0 hf]
  congr 1
  have inv : Function.LeftInverse (fun y => g3 c L i (g2 c L i (g1 c L i y)))
      (fun y => g1 c L i (g2 c L i (g3 c L i y))) := fun y => by
    simp only [g1_inv c L i _, g2_inv c L i _, g3_inv c L i _]
  have inv' : Function.RightInverse (fun y => g3 c L i (g2 c L i (g1 c L i y)))
      (fun y => g1 c L i (g2 c L i (g3 c L i y))) := fun y => by
    simp only [g1_inv c L i _, g2_inv c L i _, g3_inv c L i _]
  let E : Qubits (Big c L i) ≃ Qubits (Big c L i) := ⟨_, _, inv, inv'⟩
  rw [← E.sum_comp (fun y => if g3 c L i (g2 c L i (g1 c L i y)) (X c L i (kW i)) = false then
    Complex.normSq (v3 c L i C φ u0 f y) else 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e1 : g3 c L i (g2 c L i (g1 c L i (E y))) = y := inv y
  have e2 : v4 y = v3 c L i C φ u0 f (E y) := by
    rw [hv4, hD, decide_acts c L i]
    rfl
  rw [e1, e2]

end Run

/-! ## The reduction -/

lemma polyBound_le_pow {p : ℕ → ℕ} (hp : PolyBound p) :
    ∃ k N : ℕ, ∀ n, N ≤ n → p n ≤ (n + 1) ^ k := by
  obtain ⟨P, hP⟩ := hp
  refine ⟨P.natDegree + 1, ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j, fun n hn => ?_⟩
  refine (hP n).trans ?_
  rw [Polynomial.eval_eq_sum_range]
  have : ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * n ^ j ≤
      (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j) * (n + 1) ^ P.natDegree := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_
    have hj' : j ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact (Nat.pow_le_pow_left (Nat.le_succ n) j).trans (Nat.pow_le_pow_right (by omega) hj')
  refine this.trans ?_
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

/-- A negligible function is not infinitely often at least an inverse polynomial. -/
lemma not_often {μ : ℕ → ℝ} (hμ : Negligible μ) {p : ℕ → ℕ} (hp : PolyBound p)
    (hp0 : ∀ n, 0 < p n) (Λ : Set ℕ) (hΛ : ∀ N, ∃ n, N ≤ n ∧ n ∈ Λ)
    (h : ∀ n ∈ Λ, 1 / (p n : ℝ) ≤ μ n) : False := by
  obtain ⟨k, N, hk⟩ := polyBound_le_pow hp
  obtain ⟨N', hN'⟩ := hμ.2 k
  obtain ⟨n, hn, hnΛ⟩ := hΛ (max N N')
  have h1 := h n hnΛ
  have h2 := hN' n (le_trans (le_max_right _ _) hn)
  have h3 : (p n : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
    exact_mod_cast hk n (le_trans (le_max_left _ _) hn)
  have h4 : 1 / ((n : ℝ) + 1) ^ k ≤ 1 / (p n : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hp0 n) h3
  linarith

/-- An infinitely-often noticeable oracle distinguisher contradicts indistinguishability. -/
lemma use_41 (c L i : ℕ → ℕ) (D : Bool → ℕ → Bits → Bits) (hD : IsSamplerPair c L D)
    (hind : CompIndist c c (D false) (D true))
    (S : (lam : ℕ) → OREICircuit (c lam) (L lam) (i lam)) (hS : IsOracleFamily c L i S)
    (out : (lam : ℕ) → Fin (OREIWires (c lam) (L lam) (i lam)))
    (hout : ∀ lam (b : Fin (c lam)), out lam ≠ Fin.castAdd (i lam) (Fin.castAdd (L lam) (Fin.natAdd 1 b)))
    (φ : (lam : ℕ) → EuclideanSpace ℂ (QAlgorithms.Qubits (i lam)))
    (hφ : ∀ lam, QAlgorithms.IsState (φ lam))
    (p : ℕ → ℕ) (hp : PolyBound p) (hp0 : ∀ lam, 0 < p lam) (Λ : Set ℕ)
    (hΛ : ∀ N, ∃ n, N ≤ n ∧ n ∈ Λ)
    (hadv : ∀ lam ∈ Λ, 1 / (p lam : ℝ) ≤
      |oracleAccept (c lam) (L lam) (i lam) (D false lam) (S lam) (out lam) (φ lam) -
        oracleAccept (c lam) (L lam) (i lam) (D true lam) (S lam) (out lam) (φ lam)|) : False := by
  obtain ⟨T, hT, p', hp', hp0', h⟩ :=
    TightPQRepetition.Main.lemma_4_1 c L i D hD S hS out hout φ hφ p hp hp0 Λ hadv
  exact not_often (hind T hT) hp' hp0' Λ hΛ h

lemma polyBound_aux {i : ℕ → ℕ} (hi : PolyBound i) : PolyBound (fun n => i n + (i n + 6)) :=
  polyBound_add hi (polyBound_add hi (polyBound_const 6))

end TightPQRepetition.Main.Dev.L43

namespace TightPQRepetition.Main

open QAlgorithms Matrix TightPQRepetition.Main.Dev.L43 TightPQRepetition.Main.Dev.Circ

/-- Lemma 4.3 (printed p. 15, PDF p. 17). -/
theorem chk_lemma_4_3 (c L i : ℕ → ℕ) (D : Bool → ℕ → Bits → Bits) (hD : IsSamplerPair c L D)
    (hind : CompIndist c c (D false) (D true))
    (C : (lam : ℕ) → OREICircuit (c lam) (L lam) (i lam)) (hC : IsOracleFamily c L i C)
    (φ : (lam : ℕ) → EuclideanSpace ℂ (QAlgorithms.Qubits (i lam)))
    (hφ : ∀ lam, QAlgorithms.IsState (φ lam)) :
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
      TD (flaggedReturn (c lam) (L lam) (i lam) (D false lam)
            (oracleOutput (c lam) (L lam) (i lam) (D false lam) (C lam) (φ lam)))
        (flaggedReturn (c lam) (L lam) (i lam) (D true lam)
            (oracleOutput (c lam) (L lam) (i lam) (D true lam) (C lam) (φ lam))) ≤ μ lam := by
  refine ⟨_, ?_, fun lam => le_rfl⟩
  have hgood : ∀ b lam, Good (c lam) (L lam) (D b lam) := fun b lam r hr => (hD.2.2 b).2 lam r hr
  have hR : ∀ lam, ∀ st ∈ C lam, RStep st := fun lam => hC.2.2 lam
  have h0 : ∀ lam, 0 ≤ TD (flaggedReturn (c lam) (L lam) (i lam) (D false lam)
      (oracleOutput (c lam) (L lam) (i lam) (D false lam) (C lam) (φ lam)))
      (flaggedReturn (c lam) (L lam) (i lam) (D true lam)
      (oracleOutput (c lam) (L lam) (i lam) (D true lam) (C lam) (φ lam))) := fun lam =>
    mul_nonneg (by norm_num) (traceNorm_nonneg _)
  refine ⟨h0, fun k => ?_⟩
  by_contra hcon
  push Not at hcon
  -- the two residual states
  let u : Bool → (lam : ℕ) → Qubits 1 × Qubits (i lam) → ℂ := fun b lam =>
    res (c lam) (L lam) (i lam) (C lam) (φ lam) (D b lam)
  have hu1 : ∀ b lam, nsq (u b lam) ≤ 1 := fun b lam =>
    res_le _ _ _ _ _ (hgood b lam) (hφ lam) (hR lam)
  let G : ℕ → ℝ := fun lam =>
    nsq (u false lam) * nsq (u true lam) - Complex.normSq (ip (u false lam) (u true lam))
  have hTD : ∀ lam, TD (flaggedReturn (c lam) (L lam) (i lam) (D false lam)
      (oracleOutput (c lam) (L lam) (i lam) (D false lam) (C lam) (φ lam)))
      (flaggedReturn (c lam) (L lam) (i lam) (D true lam)
      (oracleOutput (c lam) (L lam) (i lam) (D true lam) (C lam) (φ lam))) ^ 2 ≤
      (3 / 2) * ((nsq (u false lam) - nsq (u true lam)) ^ 2 + G lam) := by
    intro lam
    have hw : ∀ b, flaggedReturn (c lam) (L lam) (i lam) (D b lam)
        (oracleOutput (c lam) (L lam) (i lam) (D b lam) (C lam) (φ lam)) =
        flagged (1 - nsq (u b lam)) (returnedState (c lam) (L lam) (i lam) (D b lam)
          (oracleOutput (c lam) (L lam) (i lam) (D b lam) (C lam) (φ lam))) := by
      intro b
      unfold flaggedReturn
      rw [failWeight (hgood b lam) _ (nsq_psi _ _ _ _ _ (hgood b lam) (hφ lam) (hR lam))]
      rfl
    rw [hw false, hw true]
    refine (TD_flagged_sq (u false lam) (u true lam) _ _
      (fun p q => returnedState_apply (hgood false lam) _ p q)
      (fun p q => returnedState_apply (hgood true lam) _ p q)).trans (le_of_eq ?_)
    simp only [G]
    ring
  let P : ℕ → ℕ := fun n => (n + 1) ^ k
  have hPpos : ∀ n, (0 : ℝ) < (P n : ℝ) := fun n => by
    exact_mod_cast pow_pos (Nat.succ_pos n) k
  have hPpoly : PolyBound P := polyBound_pow (polyBound_add polyBound_id (polyBound_const 1)) k
  have hbig : ∀ N, ∃ n, N ≤ n ∧ (1 / (P n : ℝ)) ^ 2 ≤
      (3 / 2) * ((nsq (u false n) - nsq (u true n)) ^ 2 + G n) := by
    intro N
    obtain ⟨n, hn, h⟩ := hcon N
    refine ⟨n, hn, le_trans ?_ (hTD n)⟩
    have : (P n : ℝ) = ((n : ℝ) + 1) ^ k := by simp [P]
    rw [this]
    exact pow_le_pow_left₀ (by positivity) h 2
  have hpoly_i : PolyBound (fun n => i n + (i n + 6)) := polyBound_aux hC.1
  let φ' : (lam : ℕ) → EuclideanSpace ℂ (Qubits (i lam + (i lam + 6))) := fun lam =>
    adv (i lam) (φ lam) (u false lam)
  have hφ' : ∀ lam, IsState (φ' lam) := fun lam =>
    adv_state _ _ _ (hu1 false lam) (hφ lam)
  by_cases hA : ∀ N, ∃ n, N ≤ n ∧
      1 / ((2 * P n : ℕ) : ℝ) ≤ |nsq (u false n) - nsq (u true n)|
  · -- the success probabilities differ noticeably
    refine use_41 c L (fun n => i n + (i n + 6)) D hD hind
      (fun lam => circA (c lam) (L lam) (i lam) (C lam)) ⟨hpoly_i, ?_, fun lam => ?_⟩
      (fun lam => X (c lam) (L lam) (i lam) (kB (i lam))) ?_ φ' hφ' (fun n => 2 * P n)
      (polyBound_mul (polyBound_const 2) hPpoly)
      (fun n => Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos n) k))
      {n | 1 / ((2 * P n : ℕ) : ℝ) ≤ |nsq (u false n) - nsq (u true n)|} hA ?_
    · have e : (fun lam => (circA (c lam) (L lam) (i lam) (C lam)).length) =
          fun lam => (C lam).length + 7 := funext fun lam => length_circA _ _ _ _
      rw [e]
      exact polyBound_add hC.2.1 (polyBound_const 7)
    · exact (isRespectful_iff _).2 (RStep_circA _ _ _ _ (hR lam))
    · intro lam b e
      have h1 := congrArg Fin.val e
      have h2 := X_val (c lam) (L lam) (i lam) (kB (i lam))
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
      have := b.isLt
      omega
    · intro lam hlam
      have ha := fun b => acceptA (c lam) (L lam) (i lam) (C lam) (φ lam) (hR lam)
        (u false lam) (hu1 false lam) (hgood b lam)
      show _ ≤ |oracleAccept (c lam) (L lam) (i lam + (i lam + 6)) (D false lam)
            (circA (c lam) (L lam) (i lam) (C lam)) (X (c lam) (L lam) (i lam) (kB (i lam)))
            (adv (i lam) (φ lam) (u false lam)) -
          oracleAccept (c lam) (L lam) (i lam + (i lam + 6)) (D true lam)
            (circA (c lam) (L lam) (i lam) (C lam)) (X (c lam) (L lam) (i lam) (kB (i lam)))
            (adv (i lam) (φ lam) (u false lam))|
      rw [ha false, ha true]
      exact hlam
  · -- the residual states differ noticeably
    push Not at hA
    obtain ⟨N0, hN0⟩ := hA
    have hB : ∀ N, ∃ n, N ≤ n ∧ 1 / ((6 * P n ^ 2 : ℕ) : ℝ) ≤ (1 / 2) * G n := by
      intro N
      obtain ⟨n, hn, h⟩ := hbig (max N N0)
      refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
      have h2 := hN0 n (le_trans (le_max_right _ _) hn)
      set a : ℝ := 1 / (P n : ℝ) with ha
      have ha0 : 0 ≤ a := by positivity
      have e1 : 1 / ((2 * P n : ℕ) : ℝ) = a / 2 := by
        rw [ha]; push_cast; ring
      have e2 : 1 / ((6 * P n ^ 2 : ℕ) : ℝ) = a ^ 2 / 6 := by
        rw [ha]; push_cast; ring
      rw [e1] at h2
      rw [e2]
      have h3 : (nsq (u false n) - nsq (u true n)) ^ 2 ≤ (a / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
      nlinarith [sq_nonneg a]
    refine use_41 c L (fun n => i n + (i n + 6)) D hD hind
      (fun lam => circB (c lam) (L lam) (i lam) (C lam)) ⟨hpoly_i, ?_, fun lam => ?_⟩
      (fun lam => X (c lam) (L lam) (i lam) (kW (i lam))) ?_ φ' hφ' (fun n => 6 * P n ^ 2)
      (polyBound_mul (polyBound_const 6) (polyBound_pow hPpoly 2))
      (fun n => Nat.mul_pos (by norm_num) (pow_pos (pow_pos (Nat.succ_pos n) k) 2))
      {n | 1 / ((6 * P n ^ 2 : ℕ) : ℝ) ≤ (1 / 2) * G n} hB ?_
    · have e : (fun lam => (circB (c lam) (L lam) (i lam) (C lam)).length) =
          fun lam => (C lam).length + 9 * (1 + i lam) + 24 :=
        funext fun lam => length_circB _ _ _ _
      rw [e]
      exact polyBound_add (polyBound_add hC.2.1
        (polyBound_mul (polyBound_const 9) (polyBound_add (polyBound_const 1) hC.1)))
        (polyBound_const 24)
    · exact (isRespectful_iff _).2 (RStep_circB _ _ _ _ (hR lam))
    · intro lam b e
      have h1 := congrArg Fin.val e
      have h2 := X_val (c lam) (L lam) (i lam) (kW (i lam))
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
      have := b.isLt
      omega
    · intro lam hlam
      have hb := fun b => acceptB (c lam) (L lam) (i lam) (C lam) (φ lam) (hR lam)
        (u false lam) (hu1 false lam) (hgood b lam) (hφ lam)
      show _ ≤ |oracleAccept (c lam) (L lam) (i lam + (i lam + 6)) (D false lam)
            (circB (c lam) (L lam) (i lam) (C lam)) (X (c lam) (L lam) (i lam) (kW (i lam)))
            (adv (i lam) (φ lam) (u false lam)) -
          oracleAccept (c lam) (L lam) (i lam + (i lam + 6)) (D true lam)
            (circB (c lam) (L lam) (i lam) (C lam)) (X (c lam) (L lam) (i lam) (kW (i lam)))
            (adv (i lam) (φ lam) (u false lam))|
      rw [hb false, hb true]
      have hzero : nsq (u false lam) * nsq (u false lam) -
          Complex.normSq (ip (u false lam) (u false lam)) = 0 := by
        rw [ip_self, Complex.normSq_ofReal, sub_self]
      change _ ≤ |(1 - 1 / 2 * (nsq (u false lam) * nsq (u false lam) -
        Complex.normSq (ip (u false lam) (u false lam)))) - (1 - 1 / 2 * G lam)|
      rw [hzero]
      refine le_trans hlam (le_trans (le_of_eq ?_) (le_abs_self _))
      ring

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_lemma_4_3 := @TightPQRepetition.Main.chk_lemma_4_3
