-- Prove2me | solution 1 for TightPQRepetition.Main.Theorem51.normal_form_prover
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T16:05:41.265417+00:00
-- url     : https://prove2.me/submissions/5a9cbbf9-43e6-46f3-a8c4-b3fd2fb3c98b

import Mathlib
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Definitions.hex_60.hex_a1.Def_TightPQRepetition_Main_Quantum
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Definitions.hex_c8.hex_9f.Def_TightPQRepetition_Main_Reduction

section
set_option autoImplicit false

/-! A small circuit-building library for `ComputedBySize`: netlists (`Net`), finite-state
transducers (`transducer_computedBySize`) and composition (`computedBySize_comp`). -/

namespace TightPQRepetition.Main.Dev.Circ

open TightPQRepetition.Main MIPRE.SAT

/-! ## Semantics of gate lists -/

/-- The values of all gates of a gate list. -/
def vals (x : ℕ → Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun v g => v ++ [g.eval x v]) []

theorem vals_nil (x : ℕ → Bool) : vals x [] = [] := rfl

theorem vals_snoc (x : ℕ → Bool) (gs : List Gate) (g : Gate) :
    vals x (gs ++ [g]) = vals x gs ++ [g.eval x (vals x gs)] := by
  simp [vals, List.foldl_append]

theorem length_vals (x : ℕ → Bool) (gs : List Gate) : (vals x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [vals_snoc, ih]

theorem vals_take_eq (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) :
    ∀ k, k ≤ C.gates.length →
      vals x (C.gates.take k) = List.ofFn (fun i : Fin k => C.valueAt x i) := by
  intro k
  induction k with
  | zero => intro _; simp [vals_nil]
  | succ k ih =>
    intro hk
    have hk' : k < C.gates.length := hk
    rw [List.take_succ_eq_append_getElem hk', vals_snoc, ih hk'.le, List.ofFn_succ_last]
    congr 1
    congr 1
    simp only [Fin.val_last]
    rw [MIPRE.SAT.Circuit.valueAt.eq_def C x k]
    show _ = (C.gates.getD k (Gate.const false)).eval x (List.ofFn fun j : Fin k => C.valueAt x j)
    rw [List.getD_eq_getElem _ _ hk']

theorem getD_vals_eq_valueAt (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) (k : ℕ)
    (hk : k < C.gates.length) : (vals x C.gates).getD k false = C.valueAt x k := by
  have h := vals_take_eq C x C.gates.length le_rfl
  rw [List.take_length] at h
  rw [h, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- Relocate a gate by `off` positions and replace its input gates by `σ`. -/
def reloc (off : ℕ) (σ : ℕ → Gate) : Gate → Gate
  | .input i => σ i
  | .const b => .const b
  | .and u v => .and (u + off) (v + off)
  | .or u v => .or (u + off) (v + off)
  | .not u => .not (u + off)

theorem getD_append_add (a b : List Bool) (u : ℕ) :
    (a ++ b).getD (u + a.length) false = b.getD u false := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem vals_link (x y : ℕ → Bool) (p gs : List Gate) (σ : ℕ → Gate)
    (hσ : ∀ i ext, (σ i).eval x (vals x p ++ ext) = y i) :
    vals x (p ++ gs.map (reloc p.length σ)) = vals x p ++ vals y gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [vals_nil]
  | append_singleton gs g ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc, vals_snoc, ih, vals_snoc,
      List.append_assoc]
    congr 3
    have hl : p.length = (vals x p).length := (length_vals x p).symm
    cases g with
    | input i => exact hσ i _
    | const b => rfl
    | and u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | or u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | not u => simp only [reloc, Gate.eval]; rw [hl, getD_append_add]

/-! ## Netlists -/

/-- `F` (from input bits to a list of output bits) is computed by a netlist of at most `s` gates. -/
def Net (F : (ℕ → Bool) → List Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (ps : List ℕ), gs.length ≤ s ∧ (∀ p ∈ ps, p < gs.length) ∧
    ∀ x, F x = ps.map (fun p => (vals x gs).getD p false)

theorem Net.mono {F : (ℕ → Bool) → List Bool} {s t : ℕ} (h : Net F s) (hst : s ≤ t) : Net F t := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := h
  exact ⟨gs, ps, h1.trans hst, h2, h3⟩

theorem Net.congr {F G : (ℕ → Bool) → List Bool} {s : ℕ} (h : Net F s) (e : ∀ x, G x = F x) :
    Net G s := by
  have : G = F := funext e
  rwa [this]

theorem Net.nil : Net (fun _ => []) 0 := ⟨[], [], le_rfl, by simp, by simp⟩

theorem Net.const (b : Bool) : Net (fun _ => [b]) 1 :=
  ⟨[.const b], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.input (i : ℕ) : Net (fun x => [x i]) 1 :=
  ⟨[.input i], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.append {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => F x ++ G x) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  refine ⟨gs ++ hs.map (reloc gs.length .input), ps ++ qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    rcases List.mem_append.1 hp with hp | hp
    · have := h2 p hp; omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := k2 q hq; omega
  · intro x
    have e := vals_link x x gs hs .input (fun i ext => rfl)
    simp only [e, List.map_append, List.map_map, h3 x, k3 x]
    congr 1
    · refine List.map_congr_left fun p hp => ?_
      rw [List.getD_append _ _ _ _ (by rw [length_vals]; exact h2 p hp)]
    · refine List.map_congr_left fun p _ => ?_
      have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
      simp only [Function.comp]
      rw [hl, getD_append_add]

/-- Composition: feed the outputs of `F` to the inputs of `G` (missing inputs read `false`). -/
theorem Net.comp {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => G (fun i => (F x).getD i false)) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  let σ : ℕ → Gate := fun i =>
    if h : i < ps.length then .or ps[i] ps[i] else .const false
  refine ⟨gs ++ hs.map (reloc gs.length σ), qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := k2 q hq; omega
  · intro x
    have e := vals_link x (fun i => (F x).getD i false) gs hs σ (fun i ext => by
      simp only [σ]
      by_cases h : i < ps.length
      · rw [dif_pos h]
        have hlt : ps[i] < (vals x gs).length := by
          rw [length_vals]; exact h2 _ (List.getElem_mem h)
        simp only [Gate.eval, Bool.or_self]
        rw [List.getD_append _ _ _ _ hlt, h3 x]
        simp [List.getD_eq_getElem?_getD, h]
      · rw [dif_neg h, h3 x, List.getD_eq_default _ _ (by simpa using h)]
        rfl)
    simp only [e, List.map_map, k3]
    refine List.map_congr_left fun p _ => ?_
    have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
    simp only [Function.comp]
    rw [hl, getD_append_add]

theorem Net.get {F : (ℕ → Bool) → List Bool} {s : ℕ} (hF : Net F s) (i : ℕ) :
    Net (fun x => [(F x).getD i false]) (s + 1) :=
  Net.comp hF (Net.input i)

theorem Net.not {a : (ℕ → Bool) → Bool} {s : ℕ} (h : Net (fun x => [a x]) s) :
    Net (fun x => [!(a x)]) (s + 2) := by
  have g : Net (fun x => [!(x 0)]) 2 :=
    ⟨[.input 0, .not 0], [1], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp h g

theorem Net.or {a b : (ℕ → Bool) → Bool} {s t : ℕ} (ha : Net (fun x => [a x]) s)
    (hb : Net (fun x => [b x]) t) : Net (fun x => [a x || b x]) (s + t + 3) := by
  have g : Net (fun x => [x 0 || x 1]) 3 :=
    ⟨[.input 0, .input 1, .or 0 1], [2], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp (Net.append ha hb) g

theorem Net.flatMap {α : Type} (l : List α) (F : α → (ℕ → Bool) → List Bool) (s : ℕ)
    (h : ∀ a ∈ l, Net (F a) s) : Net (fun x => l.flatMap (fun a => F a x)) (l.length * s) := by
  induction l with
  | nil => simpa using Net.nil
  | cons a l ih =>
    have := Net.append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
    refine (this.congr fun x => by simp).mono ?_
    simp [Nat.add_mul, Nat.add_comm]

theorem Net.ofFn {k : ℕ} (f : Fin k → (ℕ → Bool) → Bool) (s : ℕ)
    (h : ∀ i, Net (fun x => [f i x]) s) : Net (fun x => List.ofFn (fun i => f i x)) (k * s) := by
  have := Net.flatMap (List.finRange k) (fun i x => [f i x]) s (fun i _ => h i)
  rw [List.length_finRange] at this
  refine this.congr fun x => ?_
  simp [List.ofFn_eq_map, List.map_eq_flatMap]

theorem Net.circuit (C : MIPRE.SAT.Circuit) : Net (fun x => [C.eval x]) (C.size + 1) := by
  by_cases h : C.gates = []
  · refine ((Net.const false).congr fun x => ?_).mono (by omega)
    simp [MIPRE.SAT.Circuit.eval, h]
  · have hl : C.gates.length - 1 < C.gates.length := by
      have := List.length_pos_iff.2 h; omega
    refine ⟨C.gates, [C.gates.length - 1], by simp [MIPRE.SAT.Circuit.size],
      by simpa using hl, fun x => ?_⟩
    simp only [List.map_cons, List.map_nil, MIPRE.SAT.Circuit.eval, if_neg h,
      getD_vals_eq_valueAt C x _ hl]

/-! ## `Net` and `ComputedBySize` -/

/-- The input assignment of a bit string. -/
def inp (x : Bits) : ℕ → Bool := fun i => x.getD i false

theorem net_of_computedBySize {f : Bits → Bits} {n s : ℕ} (h : ComputedBySize f n s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (s * (s + 1)) ∧
      ∀ x : Bits, x.length = n → (packOne (f x)).length ≤ s ∧
        ∀ i, (F (inp x)).getD i false = (packOne (f x)).getD i false := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  have hsize : ∀ i, (C i).size ≤ s := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans h2
  refine ⟨fun y => List.ofFn (fun i => (C i).eval y), ?_, fun x hx => ?_⟩
  · refine (Net.ofFn (fun i y => (C i).eval y) (s + 1) fun i => ?_).mono
      (Nat.mul_le_mul_right _ h1)
    exact (Net.circuit (C i)).mono (by have := hsize i; omega)
  · obtain ⟨hl, hb⟩ := h3 x hx
    refine ⟨hl.trans h1, fun i => ?_⟩
    by_cases hi : i < L
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
      exact (hb ⟨i, hi⟩).symm
    · rw [List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (by omega)]

/-! ## The `packOne` encoding -/

/-- `packOne` without its terminator. -/
def pairs (w : Bits) : Bits := w.flatMap (fun b => [true, b])

theorem packOne_eq (w : Bits) : packOne w = pairs w ++ [false] := rfl

theorem length_pairs (w : Bits) : (pairs w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [pairs] at ih ⊢; omega

theorem length_packOne (w : Bits) : (packOne w).length = 2 * w.length + 1 := by
  simp [packOne_eq, length_pairs]

theorem getD_packOne (w : Bits) (k : ℕ) : (packOne w).getD k false = (pairs w).getD k false := by
  rw [packOne_eq]
  by_cases h : k < (pairs w).length
  · rw [List.getD_append _ _ _ _ h]
  · have h' : (pairs w).length ≤ k := Nat.le_of_not_lt h
    rw [List.getD_append_right _ _ _ _ h', List.getD_eq_default _ _ h']
    cases k - (pairs w).length <;> simp

theorem getD_packOne_even (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i) false = decide (i < w.length) := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

theorem getD_packOne_odd (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i + 1) false = w.getD i false := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

/-! ## Composition -/

/-! ## Finite-state transducers -/

section Machine

variable {N M : ℕ} (δ : Fin N → Bool → Fin N) (E : Fin N → Bool → Fin M → Bool) (q0 : Fin N)

end Machine

section Transducer

variable {σ : Type} (δ : σ → Bool → σ) (out : σ → Bool → Bits)

end Transducer

/-! ## Polynomial bounds -/

theorem eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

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

lemma permMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) (v : ι → ℂ) (y : ι) : (permMat f *ᵥ v) y = v (f y) := by
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · rw [if_pos (hf y).symm, one_mul]
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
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

/-- The circuit `c` maps the basis state `y` to the basis state `y'`. -/
def Maps {n : ℕ} (c : QCircuit n) (y y' : Qubits n) : Prop :=
  c.unitary *ᵥ Pi.single y 1 = Pi.single y' 1

lemma unitary_append {n : ℕ} (c d : QCircuit n) :
    Circuit.unitary (c ++ d) = Circuit.unitary d * Circuit.unitary c := by
  simp [Circuit.unitary]

lemma unitary_cons {n : ℕ} (g : GateApp smallGates n) (c : QCircuit n) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

lemma unitary_nil {n : ℕ} : Circuit.unitary ([] : QCircuit n) = 1 := rfl

lemma Maps.nil {n : ℕ} (y : Qubits n) : Maps ([] : QCircuit n) y y := by
  unfold Maps
  rw [unitary_nil, Matrix.one_mulVec]

lemma Maps.append {n : ℕ} {c d : QCircuit n} {y y' y'' : Qubits n} (h : Maps c y y')
    (k : Maps d y' y'') : Maps (c ++ d) y y'' := by
  unfold Maps at *
  rw [unitary_append, ← Matrix.mulVec_mulVec, h, k]

lemma Acts.maps {n : ℕ} {c : QCircuit n} {f : Qubits n → Qubits n} (h : Acts c f)
    (hf : Function.Involutive f) (y : Qubits n) : Maps c y (f y) := by
  unfold Maps
  rw [h]
  funext z
  simp only [Pi.single_apply]
  by_cases e : f z = y
  · rw [if_pos e, if_pos (by rw [← e, hf])]
  · rw [if_neg e, if_neg]
    rintro rfl
    exact e (hf y)

/-- `c` xors the value `h y` into the wire `t`. -/
def XorsInto {n : ℕ} (c : QCircuit n) (t : Fin n) (h : Qubits n → Bool) : Prop :=
  Acts c (fun y => Function.update y t (xor (y t) (h y)))

/-- `h` does not read the wire `t`. -/
def Ignores {n : ℕ} (h : Qubits n → Bool) (t : Fin n) : Prop :=
  ∀ y b, h (Function.update y t b) = h y

lemma XorsInto.maps {n : ℕ} {c : QCircuit n} {t : Fin n} {h : Qubits n → Bool}
    (hc : XorsInto c t h) (hi : Ignores h t) (y : Qubits n) :
    Maps c y (Function.update y t (xor (y t) (h y))) := by
  refine Acts.maps hc (fun z => ?_) y
  simp [hi z]

lemma XorsInto.nil {n : ℕ} (t : Fin n) : XorsInto ([] : QCircuit n) t (fun _ => false) := by
  intro v
  simp [unitary_nil]

lemma XorsInto.append {n : ℕ} {c d : QCircuit n} {t : Fin n} {h k : Qubits n → Bool}
    (hc : XorsInto c t h) (hd : XorsInto d t k) (hi : Ignores h t) :
    XorsInto (c ++ d) t (fun y => xor (h y) (k y)) := by
  intro v
  rw [unitary_append, ← Matrix.mulVec_mulVec, hc, hd]
  funext y
  simp only [Function.update_self, hi y, Function.update_idem]
  congr 2
  cases y t <;> cases h y <;> cases k y <;> rfl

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

/-- The value of an optional source wire. -/
def srcVal {n : ℕ} (s : Option (Fin n)) (y : Qubits n) : Bool :=
  match s with
  | none => false
  | some a => y a

lemma srcVal_ignores {n : ℕ} (s : Option (Fin n)) (t : Fin n) (hs : s ≠ some t) :
    Ignores (srcVal s) t := by
  intro y b
  cases s with
  | none => rfl
  | some a =>
    have : a ≠ t := fun e => hs (by rw [e])
    simp [srcVal, Function.update_of_ne this]

lemma exists_copy {n : ℕ} (s : Option (Fin n)) (t : Fin n) (hs : s ≠ some t) :
    ∃ c : QCircuit n, c.length ≤ 1 ∧ XorsInto c t (srcVal s) := by
  cases s with
  | none => exact ⟨[], by simp, XorsInto.nil t⟩
  | some a =>
    have : a ≠ t := fun e => hs (by rw [e])
    exact ⟨[cxApp a t this], by simp, cxApp_xors a t this⟩

lemma exists_and {n : ℕ} (s s' : Option (Fin n)) (t : Fin n) (hs : s ≠ some t)
    (hs' : s' ≠ some t) :
    ∃ c : QCircuit n, c.length ≤ 7 ∧ XorsInto c t (fun y => srcVal s y && srcVal s' y) := by
  cases s with
  | none => exact ⟨[], by simp, by simpa [srcVal] using XorsInto.nil t⟩
  | some a =>
    cases s' with
    | none => exact ⟨[], by simp, by simpa [srcVal] using XorsInto.nil t⟩
    | some b =>
      have ha : a ≠ t := fun e => hs (by rw [e])
      have hb : b ≠ t := fun e => hs' (by rw [e])
      by_cases hab : a = b
      · subst hab
        exact ⟨[cxApp a t ha], by simp, by simpa [srcVal] using cxApp_xors a t ha⟩
      · exact ⟨toffoli a b t hab ha hb, by simp [toffoli], toffoli_xors a b t hab ha hb⟩

/-- One gate of a netlist, written into the wire `t`. `ref u` is the wire holding the value of the
earlier gate `u`, and `iw` the input wires. -/
lemma exists_gate {n nx : ℕ} (iw : Fin nx → Fin n) (ref : ℕ → Option (Fin n)) (t : Fin n)
    (hi : ∀ i, iw i ≠ t) (hr : ∀ u, ref u ≠ some t) (g : MIPRE.SAT.Gate) :
    ∃ (c : QCircuit n) (h : Qubits n → Bool), c.length ≤ 9 ∧ XorsInto c t h ∧ Ignores h t ∧
      ∀ (y : Qubits n) (x : ℕ → Bool) (vs : List Bool),
        (∀ i, x i = if hh : i < nx then y (iw ⟨i, hh⟩) else false) →
        (∀ u, vs.getD u false = srcVal (ref u) y) → h y = g.eval x vs := by
  cases g with
  | input i =>
    have hs : (if hh : i < nx then some (iw ⟨i, hh⟩) else none) ≠ some t := by
      split_ifs
      · simpa using hi _
      · simp
    obtain ⟨c, hc, hx⟩ := exists_copy _ t hs
    refine ⟨c, _, by omega, hx, srcVal_ignores _ t hs, fun y x vs hxx _ => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hxx]
    split_ifs <;> rfl
  | const b =>
    cases b
    · exact ⟨[], fun _ => false, by simp, XorsInto.nil t, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    · exact ⟨[xApp t], fun _ => true, by simp, xApp_xors t, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | and u v =>
    obtain ⟨c, hc, hx⟩ := exists_and _ _ t (hr u) (hr v)
    refine ⟨c, _, by omega, hx, fun y b => ?_, fun y x vs _ hv => ?_⟩
    · simp only [srcVal_ignores _ t (hr u) y b, srcVal_ignores _ t (hr v) y b]
    · simp only [MIPRE.SAT.Gate.eval, hv]
  | or u v =>
    obtain ⟨c, hc, hx⟩ := exists_and _ _ t (hr u) (hr v)
    obtain ⟨c1, hc1, hx1⟩ := exists_copy _ t (hr u)
    obtain ⟨c2, hc2, hx2⟩ := exists_copy _ t (hr v)
    have i1 := srcVal_ignores _ t (hr u)
    have i2 := srcVal_ignores _ t (hr v)
    have ia : Ignores (fun y => srcVal (ref u) y && srcVal (ref v) y) t := fun y b => by
      simp only [i1 y b, i2 y b]
    have iac : Ignores (fun y => xor (srcVal (ref u) y && srcVal (ref v) y) (srcVal (ref u) y)) t :=
      fun y b => by simp only [i1 y b, i2 y b]
    refine ⟨(c ++ c1) ++ c2, _, by simp only [List.length_append]; omega,
      (hx.append hx1 ia).append hx2 iac, fun y b => by simp only [i1 y b, i2 y b],
      fun y x vs _ hv => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hv]
    cases srcVal (ref u) y <;> cases srcVal (ref v) y <;> rfl
  | not u =>
    obtain ⟨c1, hc1, hx1⟩ := exists_copy _ t (hr u)
    have i1 := srcVal_ignores _ t (hr u)
    refine ⟨[xApp t] ++ c1, _, by simp only [List.length_append, List.length_singleton]; omega,
      (xApp_xors t).append hx1 (fun _ _ => rfl), fun y b => by simp only [i1 y b],
      fun y x vs _ hv => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hv]
    cases srcVal (ref u) y <;> rfl

/-- The input assignment read off the input wires. -/
def inpOf {n nx : ℕ} (iw : Fin nx → Fin n) (y : Qubits n) : ℕ → Bool :=
  fun i => if h : i < nx then y (iw ⟨i, h⟩) else false

/-- **Reversible netlist simulation.** A gate list is simulated by a circuit over `smallGates` of
size `≤ 9 · length`, writing the value of gate `k` into the fresh ancilla `aw k`. -/
theorem exists_sim {n nx : ℕ} (iw : Fin nx → Fin n) (gs : List MIPRE.SAT.Gate)
    (aw : Fin gs.length → Fin n) (haw : Function.Injective aw) (hd : ∀ i k, iw i ≠ aw k) :
    ∃ c : QCircuit n, c.length ≤ 9 * gs.length ∧
      ∀ y : Qubits n, (∀ k, y (aw k) = false) →
        ∃ y' : Qubits n, Maps c y y' ∧ (∀ a, (∀ k, aw k ≠ a) → y' a = y a) ∧
          ∀ k : Fin gs.length, y' (aw k) = (vals (inpOf iw y) gs).getD k false := by
  have main : ∀ m, m ≤ gs.length → ∃ c : QCircuit n, c.length ≤ 9 * m ∧
      ∀ y : Qubits n, (∀ k, y (aw k) = false) →
        ∃ y' : Qubits n, Maps c y y' ∧
          (∀ a, (∀ k : Fin gs.length, k.val < m → aw k ≠ a) → y' a = y a) ∧
          ∀ k : Fin gs.length, k.val < m →
            y' (aw k) = (vals (inpOf iw y) (gs.take m)).getD k false := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], by simp, fun y _ => ⟨y, Maps.nil y, fun _ _ => rfl, fun k hk => by omega⟩⟩
    | succ m ih =>
      intro hm
      have hml : m < gs.length := hm
      obtain ⟨c, hc, hcm⟩ := ih (by omega)
      let t := aw ⟨m, hml⟩
      let ref : ℕ → Option (Fin n) := fun u =>
        if h : u < m then some (aw ⟨u, by omega⟩) else none
      have hr : ∀ u, ref u ≠ some t := by
        intro u
        simp only [ref]
        split_ifs with h
        · intro e
          have := haw (Option.some.inj e)
          simp only [Fin.mk.injEq] at this
          omega
        · simp
      obtain ⟨d, h, hd9, hx, hig, hev⟩ := exists_gate iw ref t (fun i => hd i _) hr gs[m]
      refine ⟨c ++ d, by simp only [List.length_append]; omega, fun y hy => ?_⟩
      obtain ⟨y1, h1, h2, h3⟩ := hcm y hy
      refine ⟨_, h1.append (hx.maps hig y1), ?_, ?_⟩
      · intro a ha
        have hat : a ≠ t := fun e => ha ⟨m, hml⟩ (by simp) e.symm
        rw [Function.update_of_ne hat]
        exact h2 a (fun k hk => ha k (by omega))
      · have hlen : (vals (inpOf iw y) (gs.take m)).length = m := by
          rw [length_vals, List.length_take]; omega
        have htk : vals (inpOf iw y) (gs.take (m + 1)) =
            vals (inpOf iw y) (gs.take m) ++
              [gs[m].eval (inpOf iw y) (vals (inpOf iw y) (gs.take m))] := by
          rw [List.take_succ_eq_append_getElem hml, vals_snoc]
        have hy1t : y1 t = false := by
          rw [h2 t (fun k hk e => by
            have := haw e
            rw [this] at hk
            simp at hk)]
          exact hy _
        have hval : h y1 = gs[m].eval (inpOf iw y) (vals (inpOf iw y) (gs.take m)) := by
          refine hev y1 _ _ (fun i => ?_) (fun u => ?_)
          · simp only [inpOf]
            split_ifs with hi
            · exact (h2 _ (fun k _ => (hd _ k).symm)).symm
            · rfl
          · simp only [ref]
            split_ifs with hu
            · exact (h3 ⟨u, by omega⟩ hu).symm
            · rw [List.getD_eq_default _ _ (by omega)]; rfl
        intro k hk
        rw [htk]
        by_cases hkm : k.val < m
        · have hkt : aw k ≠ t := fun e => by
            have := haw e
            rw [this] at hkm
            simp at hkm
          rw [Function.update_of_ne hkt, h3 k hkm, List.getD_append _ _ _ _ (by omega)]
        · have hke : k = ⟨m, hml⟩ := Fin.ext (by simp only; omega)
          subst hke
          rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; exact le_rfl)]
          simp only [hlen, Nat.sub_self, List.getD_cons_zero]
          rw [show aw ⟨m, hml⟩ = t from rfl, Function.update_self, hy1t, hval]
          simp
  obtain ⟨c, hc, h⟩ := main gs.length le_rfl
  refine ⟨c, hc, fun y hy => ?_⟩
  obtain ⟨y', h1, h2, h3⟩ := h y hy
  refine ⟨y', h1, fun a ha => h2 a (fun k _ => ha k), fun k => ?_⟩
  rw [h3 k k.2, List.take_length]

/-! ## Copying classical values into wires -/

lemma flipMask_iff {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) :
    flipMask w x a = true ↔ ∃ i : ℕ, w[i]? = some a ∧ x[i]? = some true := by
  unfold flipMask
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨p, b⟩, hp, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    exact ⟨i, (List.getElem?_zip_eq_some.1 hi)⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨(a, true), List.mem_iff_getElem?.2 ⟨i, ?_⟩, by simp⟩
    exact List.getElem?_zip_eq_some.2 ⟨h1, h2⟩

lemma flipMask_notMem {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) (h : a ∉ w) :
    flipMask w x a = false := by
  rw [Bool.eq_false_iff, Ne, flipMask_iff]
  rintro ⟨i, h1, _⟩
  exact h (List.mem_of_getElem? h1)

lemma flipMask_cons {n : ℕ} (t : Fin n) (w : List (Fin n)) (v : Bool) (x : Bits) (a : Fin n) :
    flipMask (t :: w) (v :: x) a = (decide (t = a) && v || flipMask w x a) := by
  simp [flipMask]

/-- XOR the values of the sources `s` (a constant or a wire) into the distinct wires `w`. -/
theorem exists_xorLoad {n : ℕ} (w : List (Fin n)) (s : List (Bool ⊕ Fin n)) (hw : w.Nodup)
    (hs : ∀ a, Sum.inr a ∈ s → a ∉ w) :
    ∃ c : QCircuit n, c.length ≤ w.length ∧
      ∀ y : Qubits n,
        Maps c y (fun a => xor (y a) (flipMask w (s.map (Sum.elim id y)) a)) := by
  induction w generalizing s with
  | nil =>
    refine ⟨[], by simp, fun y => ?_⟩
    have : (fun a => xor (y a) (flipMask [] (s.map (Sum.elim id y)) a)) = y := by
      funext a; simp [flipMask]
    rw [this]; exact Maps.nil y
  | cons t w ih =>
    cases s with
    | nil =>
      refine ⟨[], by simp, fun y => ?_⟩
      have : (fun a => xor (y a) (flipMask (t :: w) (([] : List (Bool ⊕ Fin n)).map
          (Sum.elim id y)) a)) = y := by
        funext a; simp [flipMask]
      rw [this]; exact Maps.nil y
    | cons v s =>
      have ht : t ∉ w := (List.nodup_cons.1 hw).1
      obtain ⟨c, hc, hcm⟩ := ih s (List.nodup_cons.1 hw).2
        (fun a ha h => hs a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ h))
      have gate : ∃ (d : QCircuit n) (h : Qubits n → Bool), d.length ≤ 1 ∧ XorsInto d t h ∧
          Ignores h t ∧ ∀ y, h y = Sum.elim id y v := by
        cases v with
        | inl b =>
          cases b
          · exact ⟨[], fun _ => false, by simp, XorsInto.nil t, fun _ _ => rfl, fun _ => rfl⟩
          · exact ⟨[xApp t], fun _ => true, by simp, xApp_xors t, fun _ _ => rfl, fun _ => rfl⟩
        | inr a =>
          have hat : a ≠ t := fun e => hs a (by simp) (by simp [e])
          exact ⟨[cxApp a t hat], fun y => y a, by simp, cxApp_xors a t hat,
            fun y b => by simp [Function.update_of_ne hat], fun _ => rfl⟩
      obtain ⟨d, h, hd, hx, hig, hv⟩ := gate
      refine ⟨d ++ c, by simp only [List.length_append, List.length_cons]; omega, fun y => ?_⟩
      have h1 := hx.maps hig y
      set y1 := Function.update y t (xor (y t) (h y)) with hy1
      have hsrc : s.map (Sum.elim id y1) = s.map (Sum.elim id y) := by
        refine List.map_congr_left fun q hq => ?_
        cases q with
        | inl b => rfl
        | inr a =>
          have : a ≠ t := fun e => hs a (List.mem_cons_of_mem _ hq) (by simp [e])
          simp [hy1, Function.update_of_ne this]
      have h2 := hcm y1
      rw [hsrc] at h2
      have e : (fun a => xor (y a) (flipMask (t :: w) ((v :: s).map (Sum.elim id y)) a)) =
          (fun a => xor (y1 a) (flipMask w (s.map (Sum.elim id y)) a)) := by
        funext a
        rw [List.map_cons, flipMask_cons, ← hv y]
        by_cases hat : a = t
        · subst hat
          rw [flipMask_notMem w _ a ht]
          simp [hy1]
        · simp [hy1, Function.update_of_ne hat, Ne.symm hat]
      rw [e]
      exact h1.append h2

/-! ## Running a circuit on a sub-register -/

/-- The vector on the big register that is `φ` on the wires `e` and the basis state `base`
elsewhere. -/
def lift {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) : Qubits n → ℂ :=
  fun y => if ∀ a, a ∉ Set.range e → y a = base a then φ (y ∘ e) else 0

lemma lift_extend {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ)
    (z : Qubits k) : lift e base φ (Function.extend e z base) = φ z := by
  unfold lift
  have h : ∀ a, a ∉ Set.range e → Function.extend e z base a = base a :=
    fun a ha => Function.extend_apply' _ _ _ ha
  rw [if_pos h]
  congr 1
  funext b
  exact e.injective.extend_apply _ _ _

lemma eq_extend {k n : ℕ} (e : Fin k ↪ Fin n) (base y : Qubits n)
    (h : ∀ a, a ∉ Set.range e → y a = base a) : Function.extend e (y ∘ e) base = y := by
  funext a
  by_cases ha : a ∈ Set.range e
  · obtain ⟨b, rfl⟩ := ha
    exact e.injective.extend_apply _ _ _
  · rw [Function.extend_apply' _ _ _ ha, h a ha]

lemma lift_eq_sum {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    lift e base φ = ∑ z : Qubits k, φ z • Pi.single (Function.extend e z base) (1 : ℂ) := by
  funext y
  rw [Finset.sum_apply]
  by_cases h : ∀ a, a ∉ Set.range e → y a = base a
  · rw [Finset.sum_eq_single (y ∘ e)]
    · rw [Pi.smul_apply, eq_extend e base y h, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact if_pos h
    · intro z _ hz
      rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
      intro e'
      apply hz
      funext b
      rw [e']
      exact (e.injective.extend_apply _ _ _).symm
    · simp
  · rw [lift, if_neg h, Finset.sum_eq_zero]
    intro z _
    rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
    intro e'
    apply h
    intro a ha
    rw [e', Function.extend_apply' _ _ _ ha]

lemma embed_lift {k m n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ) (w : Fin m ↪ Fin k)
    (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    embedOp M (w.trans e) *ᵥ lift e base φ = lift e base (embedOp M w *ᵥ φ) := by
  funext y
  rw [embedOp_mulVec]
  have key : ∀ u : Qubits m,
      lift e base φ (Function.extend (w.trans e) u y) =
        if ∀ a, a ∉ Set.range e → y a = base a then φ (Function.extend w u (y ∘ e)) else 0 := by
    intro u
    have off : ∀ a, a ∉ Set.range e → Function.extend (w.trans e) u y a = y a := by
      intro a ha
      refine Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => ha ⟨w i, hi⟩)
    have on : Function.extend (w.trans e) u y ∘ e = Function.extend w u (y ∘ e) := by
      funext b
      by_cases hb : b ∈ Set.range w
      · obtain ⟨i, rfl⟩ := hb
        rw [w.injective.extend_apply]
        exact (w.trans e).injective.extend_apply u y i
      · rw [Function.extend_apply' _ _ _ hb]
        exact Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hb ⟨i, e.injective hi⟩)
    unfold lift
    rw [on]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h a ha; rw [← off a ha]; exact h a ha
    · intro h a ha; rw [off a ha]; exact h a ha
  simp only [key]
  unfold lift
  split_ifs
  · rw [embedOp_mulVec]; rfl
  · simp

/-- A gate placed on the wires `e` of a bigger register. -/
def shiftGate {k n : ℕ} (e : Fin k ↪ Fin n) (g : GateApp smallGates k) : GateApp smallGates n :=
  ⟨g.gate, g.mem, g.wires.trans e⟩

lemma shift_lift {k n : ℕ} (c : QCircuit k) (e : Fin k ↪ Fin n) (base : Qubits n)
    (φ : Qubits k → ℂ) :
    Circuit.unitary (c.map (shiftGate e)) *ᵥ lift e base φ = lift e base (c.unitary *ᵥ φ) := by
  induction c generalizing φ with
  | nil => simp [unitary_nil]
  | cons g c ih =>
    rw [List.map_cons, unitary_cons, unitary_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have : embedOp (shiftGate e g).gate.mat (shiftGate e g).wires *ᵥ lift e base φ =
        lift e base (embedOp g.gate.mat g.wires *ᵥ φ) := embed_lift _ _ _ _ _
    rw [this, ih]

lemma norm_lift {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    ‖(WithLp.toLp 2 (lift e base φ) : EuclideanSpace ℂ (Qubits n))‖ =
      ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (Qubits k))‖ := by
  classical
  have key : ∑ y, ‖lift e base φ y‖ ^ 2 = ∑ z, ‖φ z‖ ^ 2 := by
    have hinj : Function.Injective (fun z : Qubits k => Function.extend e z base) := by
      intro a b h
      funext i
      have := congrFun h (e i)
      simpa [e.injective.extend_apply] using this
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun z : Qubits k => Function.extend e z base)),
      Finset.sum_image (fun a _ b _ h => hinj h)]
    · simp only [lift_extend]
    · intro y _ hy
      have : ¬ ∀ a, a ∉ Set.range e → y a = base a := fun h =>
        hy (Finset.mem_image.2 ⟨y ∘ e, Finset.mem_univ _, eq_extend e base y h⟩)
      have h0 : lift e base φ y = 0 := if_neg this
      rw [h0]; simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt key

/-! ## Precomposition of a distinguisher -/

lemma loadX_mulVec {n : ℕ} (w : List (Fin n)) (x : Bits) (v : Qubits n → ℂ) (y : Qubits n) :
    (loadX w x *ᵥ v) y = v (fun a => xor (y a) (flipMask w x a)) := by
  have hf : Function.Involutive (fun z : Qubits n => fun a => xor (z a) (flipMask w x a)) := by
    intro z; funext a; simp
  exact permMat_mulVec _ hf v y

/-! ## Wirings: strings whose bits are constants or bits of a netlist output -/

end TightPQRepetition.Main.Dev.Rev
end

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.Prob

open QAlgorithms Matrix TightPQRepetition.Main

lemma outcomeList_snoc (S : Strategy) {m : ℕ} (f : S.Outcomes (m + 1)) :
    S.outcomeList f = S.outcomeList (m := m) (fun j => f j.castSucc) ++ [toBits (f (Fin.last m))] := by
  unfold Strategy.outcomeList
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

lemma run_append (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (cs : List Bits)
    (c : Bits) : S.run query u (cs ++ [c]) = S.runStep query u (S.run query u cs) c := by
  simp [Strategy.run, List.foldl_append]

end TightPQRepetition.Main.Dev.Prob
end

section
set_option autoImplicit false

/-! Purification of a prover into normal form: the construction and its semantics. -/

namespace TightPQRepetition.Main.Dev.T51N

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
open TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob

/-! ## Strings -/

lemma unpackAux_packOne (x rest cur : Bits) :
    unpackAux (packOne x ++ rest) cur = (cur.reverse ++ x) :: unpackAux rest [] := by
  induction x generalizing cur with
  | nil => simp [packOne, unpackAux]
  | cons b x ih =>
    have e : packOne (b :: x) ++ rest = true :: b :: (packOne x ++ rest) := by
      simp [packOne]
    rw [e, unpackAux, ih]
    simp

lemma unpack_pack (l : List Bits) : unpack (pack l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : pack (x :: l) = packOne x ++ pack l := by simp [pack]
    unfold unpack at ih ⊢
    rw [e, unpackAux_packOne, ih]
    simp

lemma unpackAux_trues (n : ℕ) : ∀ cur : Bits, unpackAux (List.replicate n true) cur = [] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro cur
    match n with
    | 0 => simp [unpackAux]
    | 1 => simp [List.replicate, unpackAux]
    | n + 2 =>
      simp only [List.replicate_succ, unpackAux]
      exact ih n (by omega) _

lemma unpackAux_append_trues (n : ℕ) (a cur : Bits) :
    unpackAux (a ++ List.replicate n true) cur = unpackAux a cur := by
  induction a, cur using unpackAux.induct with
  | case1 cur => simp [unpackAux, unpackAux_trues]
  | case2 rest cur ih => simp [unpackAux, ih]
  | case3 b rest cur ih => simp [unpackAux, ih]
  | case4 cur =>
    cases n with
    | zero => simp
    | succ n => simp [List.replicate_succ, unpackAux, unpackAux_trues]

/-- Padding with `true`s: the canonical fixed-length answer. -/
def pad (N : ℕ) (a : Bits) : Bits := a ++ List.replicate (N - a.length) true

lemma length_pad {N : ℕ} {a : Bits} (h : a.length ≤ N) : (pad N a).length = N := by
  simp [pad]; omega

lemma coordMsg_pad (i N : ℕ) (a : Bits) : coordMsg i (pad N a) = coordMsg i a := by
  unfold coordMsg unpack pad
  rw [unpackAux_append_trues]

lemma ofFn_pad {N : ℕ} {a : Bits} (h : a.length ≤ N) :
    List.ofFn (fun i : Fin N => (packOne a).getD (2 * i.val + 1) false
      || !((packOne a).getD (2 * i.val) false)) = pad N a := by
  refine List.ext_getElem (by simp [length_pad h]) fun j h1 h2 => ?_
  rw [List.getElem_ofFn]
  simp only [getD_packOne_even, getD_packOne_odd, pad]
  by_cases hj : j < a.length
  · simp [hj, List.getElem_append_left hj]
  · rw [List.getElem_append_right (Nat.le_of_not_lt hj)]
    simp [hj]

lemma length_pack (l : List Bits) : (pack l).length = (l.map fun x => 2 * x.length + 1).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : pack (x :: l) = packOne x ++ pack l := by simp [pack]
    rw [e, List.length_append, length_packOne, ih]
    simp

lemma length_pack_congr (l l' : List Bits) (h : l.map List.length = l'.map List.length) :
    (pack l).length = (pack l').length := by
  have key : ∀ l : List Bits,
      (pack l).length = ((l.map List.length).map fun n => 2 * n + 1).sum := by
    intro l
    rw [length_pack, List.map_map]; rfl
  rw [key, key, h]

lemma getD_toBits {n : ℕ} (x : Qubits n) (i : Fin n) : (toBits x).getD i.val false = x i := by
  simp [toBits]

lemma ofFn_getD (n : ℕ) (a : Bits) (h : a.length = n) :
    List.ofFn (fun i : Fin n => a.getD i.val false) = a := by
  subst h
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  rw [List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h2

lemma toBits_inj {n : ℕ} {x y : Qubits n} (h : toBits x = toBits y) : x = y :=
  List.ofFn_inj.1 h

/-! ## Wires -/

lemma flipMask_ofFn {n k : ℕ} (g : Fin k → Fin n) (hg : Function.Injective g) (x : Bits)
    (i : Fin k) : flipMask (List.ofFn g) x (g i) = x.getD i.val false := by
  rw [Bool.eq_iff_iff, flipMask_iff]
  constructor
  · rintro ⟨j, h1, h2⟩
    rw [List.getElem?_ofFn] at h1
    split at h1
    · rename_i hj
      have := congrArg Fin.val (hg (Option.some.inj h1))
      simp only at this
      subst this
      rw [List.getD_eq_getElem?_getD, h2]; rfl
    · cases h1
  · intro h
    refine ⟨i.val, by simp [List.getElem?_ofFn], ?_⟩
    rw [List.getD_eq_getElem?_getD] at h
    cases hx : x[i.val]? with
    | none => rw [hx] at h; cases h
    | some b => rw [hx] at h; simp only [Option.getD_some] at h; rw [h]

lemma flipMask_truncate {n : ℕ} (w : List (Fin n)) (x : Bits) :
    flipMask w (List.ofFn (fun i : Fin w.length => x.getD i.val false)) = flipMask w x := by
  funext a
  rw [Bool.eq_iff_iff, flipMask_iff, flipMask_iff]
  constructor
  · rintro ⟨i, h1, h2⟩
    refine ⟨i, h1, ?_⟩
    rw [List.getElem?_ofFn] at h2
    split at h2
    · have h3 := Option.some.inj h2
      simp only at h3
      rw [List.getD_eq_getElem?_getD] at h3
      cases hx : x[i]? with
      | none => rw [hx] at h3; cases h3
      | some b => rw [hx] at h3; simp only [Option.getD_some] at h3; rw [h3]
    · cases h2
  · rintro ⟨i, h1, h2⟩
    refine ⟨i, h1, ?_⟩
    have hi : i < w.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at h1
      cases h1
    rw [List.getElem?_ofFn, dif_pos hi]
    simp [List.getD_eq_getElem?_getD, h2]

lemma flipMask_map {k n : ℕ} (e : Fin k ↪ Fin n) (w : List (Fin k)) (x : Bits) (i : Fin k) :
    flipMask (w.map e) x (e i) = flipMask w x i := by
  rw [Bool.eq_iff_iff, flipMask_iff, flipMask_iff]
  refine exists_congr fun j => and_congr_left' ?_
  rw [List.getElem?_map]
  cases w[j]? with
  | none => simp
  | some b => simp [e.injective.eq_iff]

/-! ## Circuits with a restricted support -/

/-- All gates of `d` act on wires satisfying `P`. -/
def Within {n : ℕ} (P : Fin n → Prop) (d : QCircuit n) : Prop := ∀ g ∈ d, ∀ i, P (g.wires i)

lemma within_shift {k n : ℕ} (P : Fin n → Prop) (e : Fin k ↪ Fin n) (h : ∀ b, P (e b))
    (c : QCircuit k) : Within P (c.map (shiftGate e)) := by
  intro g hg i
  obtain ⟨g', _, rfl⟩ := List.mem_map.1 hg
  exact h _

lemma maps_shift {k n : ℕ} (e : Fin k ↪ Fin n) (c : QCircuit k) (y : Qubits n) (z : Qubits k)
    (h : Maps c (y ∘ e) z) : Maps (c.map (shiftGate e)) y (Function.extend e z y) := by
  have single : ∀ w : Qubits k,
      lift e y (Pi.single w (1 : ℂ)) = Pi.single (Function.extend e w y) 1 := by
    intro w
    rw [lift_eq_sum, Finset.sum_eq_single w]
    · simp
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_smul]
    · simp
  have e0 : Function.extend e (y ∘ e) y = y := eq_extend e y y (fun _ _ => rfl)
  unfold Maps at *
  have e1 : (Pi.single y (1 : ℂ) : Qubits n → ℂ) = lift e y (Pi.single (y ∘ e) 1) := by
    rw [single, e0]
  rw [e1, shift_lift, h, single]

lemma exists_sub {n : ℕ} (P : Fin n → Prop) :
    ∃ (k : ℕ) (e : Fin k ↪ Fin n), (∀ b, P (e b)) ∧ ∀ a, P a → ∃ b, e b = a := by
  classical
  let q := (Fintype.equivFin {a : Fin n // P a}).symm
  refine ⟨_, q.toEmbedding.trans (Function.Embedding.subtype P), fun b => (q b).2, fun a ha => ?_⟩
  exact ⟨q.symm ⟨a, ha⟩, by simp⟩

lemma within_sim {n nx : ℕ} (P : Fin n → Prop) (iw : Fin nx → Fin n) (gs : List MIPRE.SAT.Gate)
    (aw : Fin gs.length → Fin n) (haw : Function.Injective aw) (hd : ∀ i k, iw i ≠ aw k)
    (h1 : ∀ i, P (iw i)) (h2 : ∀ k, P (aw k)) :
    ∃ c : QCircuit n, c.length ≤ 9 * gs.length ∧ Within P c ∧
      ∀ y : Qubits n, (∀ k, y (aw k) = false) →
        ∃ y' : Qubits n, Maps c y y' ∧ (∀ a, (∀ k, aw k ≠ a) → y' a = y a) ∧
          ∀ k : Fin gs.length, y' (aw k) = (vals (inpOf iw y) gs).getD k false := by
  obtain ⟨m, e, he, hs⟩ := exists_sub P
  choose iw' hiw using fun i => hs _ (h1 i)
  choose aw' haw' using fun k => hs _ (h2 k)
  obtain ⟨c, hc, hm⟩ := exists_sim iw' gs aw'
    (fun a b h => haw (by rw [← haw' a, ← haw' b, h]))
    (fun i k h => hd i k (by rw [← hiw i, ← haw' k, h]))
  refine ⟨c.map (shiftGate e), by simpa using hc, within_shift P e he c, fun y hy => ?_⟩
  obtain ⟨z, h3, h4, h5⟩ := hm (y ∘ e) (fun k => by simp [haw', hy])
  have hinp : inpOf iw' (y ∘ e) = inpOf iw y := by
    funext i
    unfold inpOf
    split_ifs
    · simp [hiw]
    · rfl
  refine ⟨_, maps_shift e c y z h3, fun a ha => ?_, fun k => ?_⟩
  · by_cases h : ∃ b, e b = a
    · obtain ⟨b, rfl⟩ := h
      rw [e.injective.extend_apply, h4 b (fun k hk => ha k (by rw [← haw' k, hk]))]
      rfl
    · rw [Function.extend_apply' _ _ _ h]
  · rw [← haw' k, e.injective.extend_apply, h5, hinp]

lemma within_xorLoad {n : ℕ} (P : Fin n → Prop) (w : List (Fin n)) (s : List (Bool ⊕ Fin n))
    (hw : w.Nodup) (hs : ∀ a, Sum.inr a ∈ s → a ∉ w)
    (h1 : ∀ a ∈ w, P a) (h2 : ∀ a, Sum.inr a ∈ s → P a) :
    ∃ c : QCircuit n, c.length ≤ w.length ∧ Within P c ∧
      ∀ y : Qubits n,
        Maps c y (fun a => xor (y a) (flipMask w (s.map (Sum.elim id y)) a)) := by
  obtain ⟨m, e, he, hsur⟩ := exists_sub P
  have hw' : ∃ w' : List (Fin m), w = w'.map e := by
    have : w ∈ Set.range (List.map e) := by
      rw [Set.range_list_map]
      exact fun a ha => hsur a (h1 a ha)
    obtain ⟨w', h⟩ := this
    exact ⟨w', h.symm⟩
  have hs' : ∃ s' : List (Bool ⊕ Fin m), s = s'.map (Sum.map id e) := by
    have : s ∈ Set.range (List.map (Sum.map (id : Bool → Bool) e)) := by
      rw [Set.range_list_map]
      intro a ha
      cases a with
      | inl b => exact ⟨.inl b, rfl⟩
      | inr a =>
        obtain ⟨b, hb⟩ := hsur a (h2 a ha)
        exact ⟨.inr b, by simp [hb]⟩
    obtain ⟨s', h⟩ := this
    exact ⟨s', h.symm⟩
  obtain ⟨w', rfl⟩ := hw'
  obtain ⟨s', rfl⟩ := hs'
  obtain ⟨c, hc, hm⟩ := exists_xorLoad w' s' (List.Nodup.of_map _ hw) (fun a ha h => by
    refine hs (e a) (List.mem_map.2 ⟨.inr a, ha, rfl⟩) (List.mem_map_of_mem h))
  refine ⟨c.map (shiftGate e), by simpa using hc, within_shift P e he c, fun y => ?_⟩
  have hsrc : (s'.map (Sum.map id e)).map (Sum.elim id y) =
      s'.map (Sum.elim id (y ∘ e)) := by
    rw [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    cases a <;> rfl
  have := maps_shift e c y _ (hm (y ∘ e))
  have e1 : Function.extend e (fun a => xor ((y ∘ e) a)
        (flipMask w' (s'.map (Sum.elim id (y ∘ e))) a)) y =
      fun a => xor (y a) (flipMask (w'.map e) (s'.map (Sum.elim id (y ∘ e))) a) := by
    funext a
    by_cases h : ∃ b, e b = a
    · obtain ⟨b, rfl⟩ := h
      rw [e.injective.extend_apply, flipMask_map]
      rfl
    · rw [Function.extend_apply' _ _ _ h, flipMask_notMem _ _ _ (fun hm => by
        obtain ⟨b, _, hb⟩ := List.mem_map.1 hm
        exact h ⟨b, hb⟩), Bool.xor_false]
  rw [e1] at this
  rw [hsrc]
  exact this

/-! ## A register split into a core and a memory -/

section Split

variable {k : ℕ} {Mem : Type} [Fintype Mem]

/-- The core wires. -/
def ce (k : ℕ) (Mem : Type) [Fintype Mem] : Fin k ↪ Fin (k + Fintype.card Mem) :=
  Fin.castAddEmb _

/-- The memory wire `w`. -/
noncomputable def mw (k : ℕ) {Mem : Type} [Fintype Mem] (w : Mem) : Fin (k + Fintype.card Mem) :=
  Fin.natAdd k (Fintype.equivFin Mem w)

lemma mw_inj : Function.Injective (mw k (Mem := Mem)) := fun a b h =>
  (Fintype.equivFin Mem).injective (Fin.natAdd_injective _ _ h)

lemma mw_ne_ce (w : Mem) (i : Fin k) : mw k w ≠ ce k Mem i := by
  intro h
  have := congrArg Fin.val h
  simp [mw, ce] at this
  omega

/-- The basis string with core part `z` and memory `M`. -/
noncomputable def glue (z : Qubits k) (M : Mem → Bool) : Qubits (k + Fintype.card Mem) :=
  Fin.addCases z (fun i => M ((Fintype.equivFin Mem).symm i))

@[simp] lemma glue_ce (z : Qubits k) (M : Mem → Bool) (i : Fin k) :
    glue z M (ce k Mem i) = z i := by
  simp [glue, ce]

@[simp] lemma glue_mw (z : Qubits k) (M : Mem → Bool) (w : Mem) :
    glue z M (mw k w) = M w := by
  simp [glue, mw]

lemma wire_cases (a : Fin (k + Fintype.card Mem)) :
    (∃ i, a = ce k Mem i) ∨ ∃ w : Mem, a = mw k w := by
  refine Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun i => Or.inr ?_) a
  exact ⟨(Fintype.equivFin Mem).symm i, by simp [mw]⟩

lemma eq_glue (y : Qubits (k + Fintype.card Mem)) (z : Qubits k) (M : Mem → Bool)
    (h1 : ∀ i, y (ce k Mem i) = z i) (h2 : ∀ w, y (mw k w) = M w) : y = glue z M := by
  funext a
  rcases wire_cases a with ⟨i, rfl⟩ | ⟨w, rfl⟩
  · rw [h1, glue_ce]
  · rw [h2, glue_mw]

/-- The vector that is `φ` on the core and the basis state `M` on the memory. -/
noncomputable def vec (M : Mem → Bool) (φ : Qubits k → ℂ) : Qubits (k + Fintype.card Mem) → ℂ :=
  lift (ce k Mem) (glue (fun _ => false) M) φ

lemma extend_glue (z : Qubits k) (M : Mem → Bool) :
    Function.extend (ce k Mem) z (glue (fun _ => false) M) = glue z M := by
  refine eq_glue _ _ _ (fun i => (ce k Mem).injective.extend_apply _ _ _) fun w => ?_
  rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => mw_ne_ce w i hi.symm), glue_mw]

lemma vec_eq_sum (M : Mem → Bool) (φ : Qubits k → ℂ) :
    vec M φ = ∑ z : Qubits k, φ z • Pi.single (glue z M) (1 : ℂ) := by
  unfold vec
  rw [lift_eq_sum]
  simp only [extend_glue]

lemma mulVec_vec (A : Matrix (Qubits (k + Fintype.card Mem)) (Qubits (k + Fintype.card Mem)) ℂ)
    (M : Mem → Bool) (φ : Qubits k → ℂ) :
    A *ᵥ vec M φ = ∑ z : Qubits k, φ z • (A *ᵥ Pi.single (glue z M) (1 : ℂ)) := by
  rw [vec_eq_sum, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

/-- A circuit that maps `glue z M` to `glue z M'` for every `z` rewrites the memory only. -/
lemma maps_vec (c : QCircuit (k + Fintype.card Mem)) (M M' : Mem → Bool) (φ : Qubits k → ℂ)
    (h : ∀ z, Maps c (glue z M) (glue z M')) : c.unitary *ᵥ vec M φ = vec M' φ := by
  rw [mulVec_vec, vec_eq_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [h z]

/-- A circuit that permutes the core, the memory being fixed. -/
lemma maps_vec_perm (c : QCircuit (k + Fintype.card Mem)) (M : Mem → Bool) (φ : Qubits k → ℂ)
    (f : Qubits k → Qubits k) (hf : Function.Involutive f)
    (h : ∀ z, Maps c (glue z M) (glue (f z) M)) :
    c.unitary *ᵥ vec M φ = vec M (fun z => φ (f z)) := by
  rw [mulVec_vec, vec_eq_sum]
  have : ∀ z, φ z • (c.unitary *ᵥ Pi.single (glue z M) (1 : ℂ)) =
      φ z • Pi.single (glue (f z) M) (1 : ℂ) := fun z => by rw [h z]
  simp only [this]
  let e : Qubits k ≃ Qubits k := ⟨f, f, hf, hf⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun z _ => ?_
  show φ (f z) • Pi.single (glue (f (f z)) M) (1 : ℂ) = _
  rw [hf z]

/-- A circuit that records a function of the core basis state in the memory. -/
lemma maps_vec_record {m : ℕ} (c : QCircuit (k + Fintype.card Mem)) (M : Mem → Bool)
    (M' : Qubits m → Mem → Bool) (w : List (Fin k)) (hw : w.length = m) (φ : Qubits k → ℂ)
    (g : Qubits k → Qubits m) (hg : ∀ z, w.map z = toBits (g z))
    (h : ∀ z, Maps c (glue z M) (glue z (M' (g z)))) :
    c.unitary *ᵥ vec M φ = ∑ d : Qubits m, vec (M' d) (outcomeProj w (toBits d) *ᵥ φ) := by
  rw [mulVec_vec]
  have e : ∀ d : Qubits m, vec (M' d) (outcomeProj w (toBits d) *ᵥ φ) =
      ∑ z : Qubits k, (if g z = d then φ z • Pi.single (glue z (M' d)) (1 : ℂ) else 0) := by
    intro d
    rw [vec_eq_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : (outcomeProj w (toBits d) *ᵥ φ) z = if g z = d then φ z else 0 := by
      unfold outcomeProj
      rw [Matrix.mulVec_diagonal, hg]
      by_cases hd : g z = d
      · simp [hd]
      · rw [if_neg (fun h => hd (toBits_inj h)), if_neg hd, zero_mul]
    rw [this]
    split_ifs <;> simp
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (g z), if_pos (Finset.mem_univ _), h z]

/-- Loading a string into memory wires. -/
lemma loadX_vec (w : List (Fin (k + Fintype.card Mem))) (x : Bits) (M M' : Mem → Bool)
    (φ : Qubits k → ℂ) (hc : ∀ i, flipMask w x (ce k Mem i) = false)
    (hm : ∀ v, M' v = xor (M v) (flipMask w x (mw k v))) :
    loadX w x *ᵥ vec M φ = vec M' φ := by
  have key : ∀ z : Qubits k, loadX w x *ᵥ Pi.single (glue z M) (1 : ℂ) =
      Pi.single (glue z M') 1 := by
    intro z
    funext y
    rw [loadX_mulVec]
    simp only [Pi.single_apply]
    refine if_congr ?_ rfl rfl
    have e : glue z M' = fun a => xor (glue z M a) (flipMask w x a) := by
      refine (eq_glue _ _ _ (fun i => ?_) (fun v => ?_)).symm
      · simp [hc]
      · simp [hm]
    rw [e]
    constructor
    · intro h; rw [← h]; funext a; simp
    · intro h; rw [h]; funext a; simp
  rw [mulVec_vec, vec_eq_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [key]

/-- Measuring memory wires. -/
lemma outcome_vec (w : List (Fin (k + Fintype.card Mem))) (a : Bits) (M : Mem → Bool)
    (φ : Qubits k → ℂ) (b : Bits) (hb : ∀ z : Qubits k, w.map (glue z M) = b) :
    outcomeProj w a *ᵥ vec M φ = if b = a then vec M φ else 0 := by
  have key : ∀ z : Qubits k, outcomeProj w a *ᵥ Pi.single (glue z M) (1 : ℂ) =
      if b = a then Pi.single (glue z M) 1 else 0 := by
    intro z
    funext y
    unfold outcomeProj
    rw [Matrix.mulVec_diagonal]
    by_cases hy : y = glue z M
    · subst hy
      rw [hb]
      split_ifs <;> simp
    · split_ifs <;> simp [hy]
  rw [mulVec_vec]
  simp only [key]
  split_ifs
  · exact (vec_eq_sum M φ).symm
  · simp

lemma norm_sq_vec (M : Mem → Bool) (φ : Qubits k → ℂ) :
    ∑ y, ‖vec M φ y‖ ^ 2 = ∑ z, ‖φ z‖ ^ 2 := by
  have h := norm_lift (ce k Mem) (glue (fun _ => false) M) φ
  have := congrArg (fun t : ℝ => t ^ 2) h
  simp only [EuclideanSpace.norm_sq_eq] at this
  exact this

/-- Vectors with distinct memories are orthogonal. -/
lemma norm_sq_sum_vec {ι : Type*} [Fintype ι] (M : ι → Mem → Bool) (φ : ι → Qubits k → ℂ)
    (P : ι → Prop) [DecidablePred P]
    (hM : ∀ i j, P i → P j → M i = M j → i = j) :
    ∑ y, ‖∑ i, (if P i then vec (M i) (φ i) else 0) y‖ ^ 2 =
      ∑ i, if P i then ∑ z, ‖φ i z‖ ^ 2 else 0 := by
  classical
  have supp : ∀ i y, (if P i then vec (M i) (φ i) else 0) y ≠ 0 →
      P i ∧ ∀ v, y (mw k v) = M i v := by
    intro i y h
    by_cases hi : P i
    · refine ⟨hi, fun v => ?_⟩
      rw [if_pos hi] at h
      unfold vec lift at h
      split at h
      · rename_i h'
        rw [h' _ (fun ⟨j, hj⟩ => mw_ne_ce v j hj.symm), glue_mw]
      · exact absurd rfl h
    · rw [if_neg hi] at h
      exact absurd rfl h
  have pt : ∀ y, ‖∑ i, (if P i then vec (M i) (φ i) else 0) y‖ ^ 2 =
      ∑ i, ‖(if P i then vec (M i) (φ i) else 0) y‖ ^ 2 := by
    intro y
    by_cases h : ∃ i, (if P i then vec (M i) (φ i) else 0) y ≠ 0
    · obtain ⟨i, hi⟩ := h
      have other : ∀ j, j ≠ i → (if P j then vec (M j) (φ j) else 0) y = 0 := by
        intro j hj
        by_contra h'
        obtain ⟨a, b⟩ := supp i y hi
        obtain ⟨c, d⟩ := supp j y h'
        exact hj (hM j i c a (funext fun v => (d v).symm.trans (b v)))
      rw [Finset.sum_eq_single i (fun j _ hj => other j hj) (by simp),
        Finset.sum_eq_single i (fun j _ hj => by rw [other j hj]; simp) (by simp)]
    · push Not at h
      simp only [h, Finset.sum_const_zero]
      simp
  simp only [pt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact norm_sq_vec _ _
  · simp

end Split

end TightPQRepetition.Main.Dev.T51N
end

section
set_option autoImplicit false

/-! The purified prover at one security parameter. -/

namespace TightPQRepetition.Main.Dev.T51N

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
open TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob

/-- The data of the construction: the prover, the number of rounds, the query lengths, the answer
length, and per round a netlist for each controller. -/
structure Ctx where
  S : Strategy
  m : ℕ
  qL : ℕ → ℕ
  N : ℕ
  gs1 : Fin m → List MIPRE.SAT.Gate
  ps1 : Fin m → List ℕ
  gs2 : Fin m → List MIPRE.SAT.Gate
  ps2 : Fin m → List ℕ

/-- Length of the view given to `toCore` in round `j`. -/
def len1 (S : Strategy) (qL : ℕ → ℕ) (j : ℕ) : ℕ :=
  (pack (zeros S.tape :: flattenPairs ((List.range j).map fun i =>
    (zeros (qL i), zeros (S.outLen i))) ++ [zeros (qL j)])).length

/-- Length of the view given to `toVerifier` in round `j`. -/
def len2 (S : Strategy) (qL : ℕ → ℕ) (j : ℕ) : ℕ :=
  (pack (zeros S.tape :: flattenPairs ((List.range (j + 1)).map fun i =>
    (zeros (qL i), zeros (S.outLen i))))).length

/-- The view of `toCore` in round `j`, from the tape and the history. -/
def view1 (u : Bits) (h : List (Bits × Bits)) (j : ℕ) : Bits :=
  pack (u :: flattenPairs (h.take j) ++ [(h.getD j ([], [])).1])

/-- The view of `toVerifier` in round `j`. -/
def view2 (u : Bits) (h : List (Bits × Bits)) (j : ℕ) : Bits :=
  pack (u :: flattenPairs (h.take (j + 1)))

structure Ctx.Good (c : Ctx) : Prop where
  valid : c.S.Valid
  lenA : ∀ j v, (c.S.toVerifier j v).length ≤ c.N
  lt1 : ∀ j, ∀ p ∈ c.ps1 j, p < (c.gs1 j).length
  lt2 : ∀ j, ∀ p ∈ c.ps2 j, p < (c.gs2 j).length
  ev1 : ∀ (j : Fin c.m) (x : Bits), x.length = len1 c.S c.qL j →
    (c.ps1 j).map (fun p => (vals (inp x) (c.gs1 j)).getD p false) =
      List.ofFn (fun i : Fin (c.S.stepAt j).inW.length => (c.S.toCore j x).getD i false)
  ev2 : ∀ (j : Fin c.m) (x : Bits), x.length = len2 c.S c.qL j →
    (c.ps2 j).map (fun p => (vals (inp x) (c.gs2 j)).getD p false) = pad c.N (c.S.toVerifier j x)

abbrev Kind (c : Ctx) (j : Fin c.m) :=
  Fin (c.qL j) ⊕ Fin (c.S.outLen j) ⊕ Fin c.N ⊕ Fin (c.gs1 j).length ⊕ Fin (c.gs2 j).length

/-- Memory wires: the tape, a constant `0` and `1`, and per round query, core outcome, answer and
ancillae. -/
abbrev Mem (c : Ctx) := Fin c.S.tape ⊕ Bool ⊕ (Σ j : Fin c.m, Kind c j)

/-- The number of qubits of the new core. -/
abbrev Ctx.n' (c : Ctx) := c.S.n + Fintype.card (Mem c)

/-- The memory contents of one round. -/
structure Rec where
  q : Bits
  o : Bits
  a : Bits
  g1 : Bits
  g2 : Bits

instance : Inhabited Rec := ⟨⟨[], [], [], [], []⟩⟩

def Rec.rd (c : Ctx) (j : Fin c.m) (r : Rec) : Kind c j → Bool :=
  Sum.elim (fun i => r.q.getD i false) (Sum.elim (fun i => r.o.getD i false)
    (Sum.elim (fun i => r.a.getD i false) (Sum.elim (fun i => r.g1.getD i false)
      (fun i => r.g2.getD i false))))

def memOf (c : Ctx) (u : Qubits c.S.tape) (R : List Rec) : Mem c → Bool :=
  Sum.elim u (Sum.elim id (fun s => Rec.rd c s.1 (R.getD s.1 default) s.2))

section Wires

variable (c : Ctx)

noncomputable def wR (j : Fin c.m) (x : Kind c j) : Fin c.n' :=
  mw c.S.n (Sum.inr (Sum.inr ⟨j, x⟩) : Mem c)

noncomputable def wT (i : Fin c.S.tape) : Fin c.n' := mw c.S.n (Sum.inl i : Mem c)

noncomputable def wB (b : Bool) : Fin c.n' := mw c.S.n (Sum.inr (Sum.inl b) : Mem c)

noncomputable abbrev wQ (j : Fin c.m) (i : Fin (c.qL j)) := wR c j (.inl i)
noncomputable abbrev wO (j : Fin c.m) (i : Fin (c.S.outLen j)) := wR c j (.inr (.inl i))
noncomputable abbrev wA (j : Fin c.m) (i : Fin c.N) := wR c j (.inr (.inr (.inl i)))
noncomputable abbrev wG1 (j : Fin c.m) (i : Fin (c.gs1 j).length) :=
  wR c j (.inr (.inr (.inr (.inl i))))
noncomputable abbrev wG2 (j : Fin c.m) (i : Fin (c.gs2 j).length) :=
  wR c j (.inr (.inr (.inr (.inr i))))

lemma wR_inj (j j' : Fin c.m) (x : Kind c j) (x' : Kind c j') (h : wR c j x = wR c j' x') :
    (⟨j, x⟩ : Σ j : Fin c.m, Kind c j) = ⟨j', x'⟩ := by
  have := mw_inj h
  exact Sum.inr_injective (Sum.inr_injective this)

lemma wR_inj' (j : Fin c.m) : Function.Injective (wR c j) := fun x x' h => by
  have := wR_inj c j j x x' h
  simpa using this

noncomputable def lQ (j : Fin c.m) : List (Fin c.n') := List.ofFn (wQ c j)
noncomputable def lO (j : Fin c.m) : List (Fin c.n') := List.ofFn (wO c j)
noncomputable def lA (j : Fin c.m) : List (Fin c.n') := List.ofFn (wA c j)

noncomputable def lQn (i : ℕ) : List (Fin c.n') := if h : i < c.m then lQ c ⟨i, h⟩ else []
noncomputable def lOn (i : ℕ) : List (Fin c.n') := if h : i < c.m then lO c ⟨i, h⟩ else []
noncomputable def lT : List (Fin c.n') := List.ofFn (wT c)

/-- `pack`, on wires. -/
noncomputable def wpack (l : List (List (Fin c.n'))) : List (Fin c.n') :=
  l.flatMap fun ws => ws.flatMap (fun w => [wB c true, w]) ++ [wB c false]

noncomputable def vw1 (j : ℕ) : List (Fin c.n') :=
  wpack c (lT c :: ((List.range j).flatMap fun i => [lQn c i, lOn c i]) ++ [lQn c j])

noncomputable def vw2 (j : ℕ) : List (Fin c.n') :=
  wpack c (lT c :: (List.range (j + 1)).flatMap fun i => [lQn c i, lOn c i])

lemma map_wpack (y : Qubits c.n') (h1 : y (wB c true) = true) (h0 : y (wB c false) = false)
    (l : List (List (Fin c.n'))) : (wpack c l).map y = pack (l.map fun ws => ws.map y) := by
  simp only [wpack, pack, List.map_flatMap, List.flatMap_map]
  congr 1
  funext ws
  simp [packOne, List.map_flatMap, List.flatMap_map, h1, h0]

lemma length_wpack (l : List (List (Fin c.n'))) :
    (wpack c l).length = (pack (l.map fun ws => zeros ws.length)).length := by
  have key : ∀ l : List (List (Fin c.n')),
      (wpack c l).length = (l.map fun ws => 2 * ws.length + 1).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons ws l ih =>
      have e : wpack c (ws :: l) =
          (ws.flatMap (fun w => [wB c true, w]) ++ [wB c false]) ++ wpack c l := by
        simp [wpack]
      have e2 : (ws.flatMap (fun w => [wB c true, w])).length = 2 * ws.length := by
        induction ws with
        | nil => rfl
        | cons a ws ih => simp [ih]; omega
      rw [e, List.length_append, List.length_append, ih, e2]
      simp
  rw [key, length_pack, List.map_map]
  congr 1
  exact List.map_congr_left fun ws _ => by simp [zeros]

lemma len_vw1 (j : ℕ) (hj : j < c.m) : (vw1 c j).length = len1 c.S c.qL j := by
  unfold vw1 len1
  rw [length_wpack]
  apply length_pack_congr
  have hf : ((List.range j).flatMap fun i => [lQn c i, lOn c i]).map
        (fun ws => (zeros ws.length).length) =
      (flattenPairs ((List.range j).map fun i =>
        (zeros (c.qL i), zeros (c.S.outLen i)))).map List.length := by
    unfold flattenPairs
    rw [List.map_flatMap, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i hi => ?_
    have hi' : i < c.m := lt_trans (List.mem_range.1 hi) hj
    simp [lQn, lOn, hi', lQ, lO, zeros]
  rw [List.map_map]
  simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, Function.comp_def]
  rw [hf]
  simp [lT, lQn, hj, lQ, zeros]

lemma len_vw2 (j : ℕ) (hj : j < c.m) : (vw2 c j).length = len2 c.S c.qL j := by
  unfold vw2 len2
  rw [length_wpack]
  apply length_pack_congr
  have hf : ((List.range (j + 1)).flatMap fun i => [lQn c i, lOn c i]).map
        (fun ws => (zeros ws.length).length) =
      (flattenPairs ((List.range (j + 1)).map fun i =>
        (zeros (c.qL i), zeros (c.S.outLen i)))).map List.length := by
    unfold flattenPairs
    rw [List.map_flatMap, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i hi => ?_
    have hi' : i < c.m := by have := List.mem_range.1 hi; omega
    simp [lQn, lOn, hi', lQ, lO, zeros]
  rw [List.map_map]
  simp only [List.map_cons, Function.comp_def]
  rw [hf]
  simp [lT, zeros]

/-- Wires that the controllers may read. -/
def IsViewWire (w : Fin c.n') : Prop :=
  (∃ i, w = wT c i) ∨ (∃ b, w = wB c b) ∨ (∃ j i, w = wQ c j i) ∨ (∃ j i, w = wO c j i)

lemma view_wpack (l : List (List (Fin c.n'))) (h : ∀ ws ∈ l, ∀ w ∈ ws, IsViewWire c w) :
    ∀ w ∈ wpack c l, IsViewWire c w := by
  intro w hw
  obtain ⟨ws, hws, hw⟩ := List.mem_flatMap.1 hw
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact h ws hws _ ha
  · rw [List.mem_singleton] at hw
    exact Or.inr (Or.inl ⟨_, hw⟩)

lemma view_lQn (i : ℕ) : ∀ w ∈ lQn c i, IsViewWire c w := by
  intro w hw
  unfold lQn at hw
  split at hw
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hw
    exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
  · cases hw

lemma view_lOn (i : ℕ) : ∀ w ∈ lOn c i, IsViewWire c w := by
  intro w hw
  unfold lOn at hw
  split at hw
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hw
    exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))
  · cases hw

lemma view_lT : ∀ w ∈ lT c, IsViewWire c w := by
  intro w hw
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hw
  exact Or.inl ⟨_, rfl⟩

lemma view_pairs (k : ℕ) :
    ∀ ws ∈ (List.range k).flatMap (fun i => [lQn c i, lOn c i]), ∀ w ∈ ws, IsViewWire c w := by
  intro ws hws
  obtain ⟨i, _, h⟩ := List.mem_flatMap.1 hws
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact view_lQn c i
  · exact view_lOn c i

lemma view_vw1 (j : ℕ) : ∀ w ∈ vw1 c j, IsViewWire c w := by
  refine view_wpack c _ fun ws hws => ?_
  rcases List.mem_append.1 hws with h | h
  · rcases List.mem_cons.1 h with rfl | h
    · exact view_lT c
    · exact view_pairs c j ws h
  · rw [List.mem_singleton] at h
    subst h
    exact view_lQn c j

lemma view_vw2 (j : ℕ) : ∀ w ∈ vw2 c j, IsViewWire c w := by
  refine view_wpack c _ fun ws hws => ?_
  rcases List.mem_cons.1 hws with rfl | h
  · exact view_lT c
  · exact view_pairs c _ ws h

lemma view_ne_G1 (w : Fin c.n') (h : IsViewWire c w) (j : Fin c.m) (k : Fin (c.gs1 j).length) :
    w ≠ wG1 c j k := by
  intro e
  rcases h with ⟨i, rfl⟩ | ⟨b, rfl⟩ | ⟨j', i, rfl⟩ | ⟨j', i, rfl⟩
  · exact Sum.inl_ne_inr (mw_inj e)
  · have := Sum.inr_injective (mw_inj e)
    cases this
  all_goals
    have := wR_inj c _ _ _ _ e
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 this
    cases eq_of_heq h

lemma view_ne_G2 (w : Fin c.n') (h : IsViewWire c w) (j : Fin c.m) (k : Fin (c.gs2 j).length) :
    w ≠ wG2 c j k := by
  intro e
  rcases h with ⟨i, rfl⟩ | ⟨b, rfl⟩ | ⟨j', i, rfl⟩ | ⟨j', i, rfl⟩
  · exact Sum.inl_ne_inr (mw_inj e)
  · have := Sum.inr_injective (mw_inj e)
    cases this
  all_goals
    have := wR_inj c _ _ _ _ e
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 this
    cases eq_of_heq h

noncomputable def src1 (j : Fin c.m) (p : ℕ) : Bool ⊕ Fin c.n' :=
  if h : p < (c.gs1 j).length then .inr (wG1 c j ⟨p, h⟩) else .inl false

noncomputable def src2 (j : Fin c.m) (p : ℕ) : Bool ⊕ Fin c.n' :=
  if h : p < (c.gs2 j).length then .inr (wG2 c j ⟨p, h⟩) else .inl false

/-! ## The circuits -/

/-- The wires round `j` may touch: all but the answer registers of other rounds. -/
def Allowed (j : Fin c.m) (a : Fin c.n') : Prop := ∀ j', j' ≠ j → ∀ i, a ≠ wA c j' i

lemma allowed_view (j : Fin c.m) (w : Fin c.n') (h : IsViewWire c w) : Allowed c j w := by
  intro j' _ i e
  rcases h with ⟨k, rfl⟩ | ⟨b, rfl⟩ | ⟨j'', k, rfl⟩ | ⟨j'', k, rfl⟩
  · exact Sum.inl_ne_inr (mw_inj e)
  · have := Sum.inr_injective (mw_inj e)
    cases this
  all_goals
    have := wR_inj c _ _ _ _ e
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 this
    cases eq_of_heq h

lemma allowed_R (j : Fin c.m) (x : Kind c j) : Allowed c j (wR c j x) := by
  intro j' hj' i e
  have := wR_inj c _ _ _ _ e
  exact hj' (Sigma.mk.inj_iff.1 this).1.symm

lemma allowed_core (j : Fin c.m) (i : Fin c.S.n) : Allowed c j (ce c.S.n (Mem c) i) :=
  fun _ _ _ e => mw_ne_ce _ i e.symm

lemma ex_sim1 (j : Fin c.m) : ∃ d : QCircuit c.n', d.length ≤ 9 * (c.gs1 j).length ∧
    Within (Allowed c j) d ∧
    ∀ y : Qubits c.n', (∀ k, y (wG1 c j k) = false) →
      ∃ y' : Qubits c.n', Maps d y y' ∧ (∀ a, (∀ k, wG1 c j k ≠ a) → y' a = y a) ∧
        ∀ k : Fin (c.gs1 j).length,
          y' (wG1 c j k) = (vals (inpOf (vw1 c j).get y) (c.gs1 j)).getD k false :=
  within_sim _ (vw1 c j).get (c.gs1 j) (wG1 c j)
    (fun a b h => by simpa using wR_inj' c j h)
    (fun i k => view_ne_G1 c _ (view_vw1 c j _ (List.get_mem _ _)) j k)
    (fun _ => allowed_view c j _ (view_vw1 c j _ (List.get_mem _ _)))
    (fun _ => allowed_R c j _)

lemma ex_sim2 (j : Fin c.m) : ∃ d : QCircuit c.n', d.length ≤ 9 * (c.gs2 j).length ∧
    Within (Allowed c j) d ∧
    ∀ y : Qubits c.n', (∀ k, y (wG2 c j k) = false) →
      ∃ y' : Qubits c.n', Maps d y y' ∧ (∀ a, (∀ k, wG2 c j k ≠ a) → y' a = y a) ∧
        ∀ k : Fin (c.gs2 j).length,
          y' (wG2 c j k) = (vals (inpOf (vw2 c j).get y) (c.gs2 j)).getD k false :=
  within_sim _ (vw2 c j).get (c.gs2 j) (wG2 c j)
    (fun a b h => by simpa using wR_inj' c j h)
    (fun i k => view_ne_G2 c _ (view_vw2 c j _ (List.get_mem _ _)) j k)
    (fun _ => allowed_view c j _ (view_vw2 c j _ (List.get_mem _ _)))
    (fun _ => allowed_R c j _)

noncomputable abbrev eS : Fin c.S.n ↪ Fin c.n' := ce c.S.n (Mem c)

lemma ex_load1 (hS : c.S.Valid) (j : Fin c.m) :
    ∃ d : QCircuit c.n', d.length ≤ ((c.S.stepAt j).inW.map (eS c)).length ∧
      Within (Allowed c j) d ∧
      ∀ y : Qubits c.n', Maps d y (fun a => xor (y a)
        (flipMask ((c.S.stepAt j).inW.map (eS c))
          (((c.ps1 j).map (src1 c j)).map (Sum.elim id y)) a)) := by
  have nd : (c.S.stepAt j).inW.Nodup := by
    unfold Strategy.stepAt
    rw [List.getD_eq_getElem?_getD]
    cases h : c.S.steps[(j : ℕ)]? with
    | none => exact List.nodup_nil
    | some s => exact (hS.2 s (List.mem_of_getElem? h)).1
  have src : ∀ a, Sum.inr a ∈ (c.ps1 j).map (src1 c j) → ∃ k, a = wG1 c j k := by
    intro a ha
    obtain ⟨p, _, hp⟩ := List.mem_map.1 ha
    unfold src1 at hp
    split at hp
    · cases hp
      exact ⟨_, rfl⟩
    · cases hp
  refine within_xorLoad _ _ _ (nd.map (eS c).injective) (fun a ha hm => ?_) (fun a ha => ?_)
    (fun a ha => ?_)
  · obtain ⟨k, rfl⟩ := src a ha
    obtain ⟨i, _, hi⟩ := List.mem_map.1 hm
    exact mw_ne_ce _ i hi.symm
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
    exact allowed_core c j i
  · obtain ⟨k, rfl⟩ := src a ha
    exact allowed_R c j _

lemma nodup_lO (j : Fin c.m) : (lO c j).Nodup :=
  List.nodup_ofFn.2 fun a b h => by simpa using wR_inj' c j h

lemma nodup_lQ (j : Fin c.m) : (lQ c j).Nodup :=
  List.nodup_ofFn.2 fun a b h => by simpa using wR_inj' c j h

lemma nodup_lA (j : Fin c.m) : (lA c j).Nodup :=
  List.nodup_ofFn.2 fun a b h => by simpa using wR_inj' c j h

lemma ex_copyO (j : Fin c.m) :
    ∃ d : QCircuit c.n', d.length ≤ (lO c j).length ∧ Within (Allowed c j) d ∧
      ∀ y : Qubits c.n', Maps d y (fun a => xor (y a)
        (flipMask (lO c j)
          (((c.S.stepAt j).outW.map fun i => (Sum.inr (eS c i) : Bool ⊕ Fin c.n')).map
            (Sum.elim id y)) a)) := by
  have src : ∀ a, Sum.inr a ∈ ((c.S.stepAt j).outW.map fun i =>
      (Sum.inr (eS c i) : Bool ⊕ Fin c.n')) → ∃ i, a = eS c i := by
    intro a ha
    obtain ⟨p, _, hp⟩ := List.mem_map.1 ha
    cases hp
    exact ⟨p, rfl⟩
  refine within_xorLoad _ _ _ (nodup_lO c j) (fun a ha hm => ?_) (fun a ha => ?_)
    (fun a ha => ?_)
  · obtain ⟨p, rfl⟩ := src a ha
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 hm
    exact mw_ne_ce _ p hi
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact allowed_R c j _
  · obtain ⟨p, rfl⟩ := src a ha
    exact allowed_core c j p

lemma ex_copyA (j : Fin c.m) :
    ∃ d : QCircuit c.n', d.length ≤ (lA c j).length ∧ Within (Allowed c j) d ∧
      ∀ y : Qubits c.n', Maps d y (fun a => xor (y a)
        (flipMask (lA c j) (((c.ps2 j).map (src2 c j)).map (Sum.elim id y)) a)) := by
  have src : ∀ a, Sum.inr a ∈ (c.ps2 j).map (src2 c j) → ∃ k, a = wG2 c j k := by
    intro a ha
    obtain ⟨p, _, hp⟩ := List.mem_map.1 ha
    unfold src2 at hp
    split at hp
    · cases hp
      exact ⟨_, rfl⟩
    · cases hp
  refine within_xorLoad _ _ _ (nodup_lA c j) (fun a ha hm => ?_) (fun a ha => ?_)
    (fun a ha => ?_)
  · obtain ⟨k, rfl⟩ := src a ha
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 hm
    have := wR_inj' c j hi
    cases this
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact allowed_R c j _
  · obtain ⟨k, rfl⟩ := src a ha
    exact allowed_R c j _

end Wires

section Circuits

variable (c : Ctx) (hS : c.S.Valid)

noncomputable def sim1 (j : Fin c.m) : QCircuit c.n' := (ex_sim1 c j).choose
noncomputable def sim2 (j : Fin c.m) : QCircuit c.n' := (ex_sim2 c j).choose
noncomputable def load1 (j : Fin c.m) : QCircuit c.n' := (ex_load1 c hS j).choose
noncomputable def copyO (j : Fin c.m) : QCircuit c.n' := (ex_copyO c j).choose
noncomputable def copyA (j : Fin c.m) : QCircuit c.n' := (ex_copyA c j).choose

noncomputable def roundCirc (j : Fin c.m) : QCircuit c.n' :=
  sim1 c j ++ load1 c hS j ++ (c.S.stepAt j).circ.map (shiftGate (eS c)) ++ copyO c j ++
    sim2 c j ++ copyA c j

noncomputable def roundStep (j : Fin c.m) : RoundStep c.n' :=
  ⟨lQ c j, roundCirc c hS j, lA c j⟩

noncomputable def uni : ℂ := (((Real.sqrt 2) ^ c.S.tape)⁻¹ : ℝ)

noncomputable def initVec : EuclideanSpace ℂ (Qubits c.n') :=
  WithLp.toLp 2 (∑ u : Qubits c.S.tape,
    vec (memOf c u []) (uni c • (c.S.init : Qubits c.S.n → ℂ)))

/-- The purified prover. -/
noncomputable def newS : Strategy where
  n := c.n'
  init := initVec c
  steps := List.ofFn (roundStep c hS)
  tape := 0
  toCore := fun _ v => (unpack v).getLastD []
  toVerifier := fun _ v => (unpack v).getLastD []

lemma stepAt_newS (j : ℕ) (hj : j < c.m) : (newS c hS).stepAt j = roundStep c hS ⟨j, hj⟩ := by
  show (List.ofFn (roundStep c hS)).getD j default = _
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

lemma within_round (j : Fin c.m) : Within (Allowed c j) (roundCirc c hS j) := by
  intro g hg
  unfold roundCirc at hg
  simp only [List.mem_append] at hg
  rcases hg with ((((h | h) | h) | h) | h) | h
  · exact (ex_sim1 c j).choose_spec.2.1 g h
  · exact (ex_load1 c hS j).choose_spec.2.1 g h
  · exact within_shift (Allowed c j) (eS c) (allowed_core c j) _ g h
  · exact (ex_copyO c j).choose_spec.2.1 g h
  · exact (ex_sim2 c j).choose_spec.2.1 g h
  · exact (ex_copyA c j).choose_spec.2.1 g h

lemma length_round (j : Fin c.m) : (roundCirc c hS j).length ≤
    9 * (c.gs1 j).length + (c.S.stepAt j).inW.length + (c.S.stepAt j).circ.length +
      c.S.outLen j + 9 * (c.gs2 j).length + c.N := by
  have h1 : (sim1 c j).length ≤ 9 * (c.gs1 j).length := (ex_sim1 c j).choose_spec.1
  have h2 : (load1 c hS j).length ≤ (c.S.stepAt j).inW.length := by
    have : (load1 c hS j).length ≤ ((c.S.stepAt j).inW.map (eS c)).length :=
      (ex_load1 c hS j).choose_spec.1
    simpa using this
  have h3 : (copyO c j).length ≤ c.S.outLen j := by
    have : (copyO c j).length ≤ (lO c j).length := (ex_copyO c j).choose_spec.1
    simpa [lO] using this
  have h4 : (sim2 c j).length ≤ 9 * (c.gs2 j).length := (ex_sim2 c j).choose_spec.1
  have h5 : (copyA c j).length ≤ c.N := by
    have : (copyA c j).length ≤ (lA c j).length := (ex_copyA c j).choose_spec.1
    simpa [lA] using this
  unfold roundCirc
  simp only [List.length_append, List.length_map]
  omega

/-! ## Memory updates -/

lemma memOf_last (u : Qubits c.S.tape) (R : List Rec) (r : Rec) (j : Fin c.m)
    (hj : R.length = j) (x : Kind c j) :
    memOf c u (R ++ [r]) (.inr (.inr ⟨j, x⟩)) = Rec.rd c j r x := by
  show Rec.rd c j ((R ++ [r]).getD j default) x = _
  rw [List.getD_append_right _ _ _ _ (by omega), hj, Nat.sub_self]
  rfl

lemma memOf_other (u : Qubits c.S.tape) (R : List Rec) (r r' : Rec) (j j' : Fin c.m)
    (hj : R.length = j) (h : j' ≠ j) (x : Kind c j') :
    memOf c u (R ++ [r]) (.inr (.inr ⟨j', x⟩)) = memOf c u (R ++ [r']) (.inr (.inr ⟨j', x⟩)) := by
  show Rec.rd c j' ((R ++ [r]).getD j' default) x = Rec.rd c j' ((R ++ [r']).getD j' default) x
  have hne : (j' : ℕ) ≠ j := fun e => h (Fin.ext e)
  have : (R ++ [r]).getD (j' : ℕ) default = (R ++ [r']).getD (j' : ℕ) default := by
    by_cases hlt : (j' : ℕ) < R.length
    · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hlt]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  rw [this]

lemma memOf_empty (u : Qubits c.S.tape) (R : List Rec) (j : Fin c.m)
    (hj : R.length = j) (x : Kind c j) :
    memOf c u (R ++ [default]) (.inr (.inr ⟨j, x⟩)) = memOf c u R (.inr (.inr ⟨j, x⟩)) := by
  rw [memOf_last c u R _ j hj]
  show _ = Rec.rd c j (R.getD j default) x
  rw [List.getD_eq_default R _ (by omega)]

lemma memOf_pad (u : Qubits c.S.tape) (R : List Rec) (j : Fin c.m)
    (hj : R.length = j) : memOf c u (R ++ [default]) = memOf c u R := by
  funext w
  rcases w with i | b | ⟨j', x⟩
  · rfl
  · rfl
  · by_cases h : j' = j
    · subst h; exact memOf_empty c u R j' hj x
    · show Rec.rd c j' ((R ++ [default]).getD j' default) x
        = Rec.rd c j' (R.getD j' default) x
      have hne : (j' : ℕ) ≠ j := fun e => h (Fin.ext e)
      by_cases hlt : (j' : ℕ) < R.length
      · rw [List.getD_append _ _ _ _ hlt]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default R _ (by omega)]

/-- Replacing the record of the current round changes only the wires of one field. -/
lemma memOf_update (u : Qubits c.S.tape) (R : List Rec) (r r' : Rec) (j : Fin c.m)
    (hj : R.length = j) (v : Mem c)
    (h : ∀ x : Kind c j, v = .inr (.inr ⟨j, x⟩) → Rec.rd c j r' x = Rec.rd c j r x) :
    memOf c u (R ++ [r']) v = memOf c u (R ++ [r]) v := by
  rcases v with i | b | ⟨j', x⟩
  · rfl
  · rfl
  · by_cases hj' : j' = j
    · subst hj'
      rw [memOf_last c u R _ j' hj, memOf_last c u R _ j' hj]
      exact h x rfl
    · exact memOf_other c u R _ _ j j' hj hj' x

/-- Recording the core outcome. -/
lemma copyO_vec (c : Ctx) (u : Qubits c.S.tape) (R : List Rec) (q G1 : Bits) (j : Fin c.m)
    (hRl : R.length = j) (ψ : Qubits c.S.n → ℂ) :
    (copyO c j).unitary *ᵥ vec (memOf c u (R ++ [⟨q, [], [], G1, []⟩])) ψ =
      ∑ d : Qubits (c.S.outLen j), vec (memOf c u (R ++ [⟨q, toBits d, [], G1, []⟩]))
        (outcomeProj (c.S.stepAt j).outW (toBits d) *ᵥ ψ) := by
  have hol : (c.S.stepAt j).outW.length = c.S.outLen j := rfl
  have key : ∀ (m : ℕ) (hm : (c.S.stepAt j).outW.length = m)
      (M' : Qubits m → Mem c → Bool),
      (∀ (z : Qubits c.S.n) (d : Qubits m), (c.S.stepAt j).outW.map z = toBits d →
        Maps (copyO c j) (glue z (memOf c u (R ++ [⟨q, [], [], G1, []⟩]))) (glue z (M' d))) →
      (copyO c j).unitary *ᵥ vec (memOf c u (R ++ [⟨q, [], [], G1, []⟩])) ψ =
        ∑ d : Qubits m, vec (M' d) (outcomeProj (c.S.stepAt j).outW (toBits d) *ᵥ ψ) := by
    intro m hm M' h
    subst hm
    have hg : ∀ z : Qubits c.S.n, (c.S.stepAt j).outW.map z =
        toBits (fun i => z ((c.S.stepAt j).outW.get i)) := by
      intro z
      refine List.ext_getElem (by simp [toBits]) fun i h1 h2 => ?_
      simp [toBits]
    exact maps_vec_record _ _ M' (c.S.stepAt j).outW rfl ψ
      (fun z i => z ((c.S.stepAt j).outW.get i)) hg (fun z => h z _ (hg z))
  have hh : ∀ (z : Qubits c.S.n) (d : Qubits (c.S.outLen j)), (c.S.stepAt j).outW.map z = toBits d →
      Maps (copyO c j) (glue z (memOf c u (R ++ [⟨q, [], [], G1, []⟩])))
        (glue z (memOf c u (R ++ [⟨q, toBits d, [], G1, []⟩]))) := by
    intro z d hd
    set y := glue z (memOf c u (R ++ [⟨q, [], [], G1, []⟩])) with hy
    have hm := (ex_copyO c j).choose_spec.2.2 y
    have hsrc : ((c.S.stepAt j).outW.map fun i => (Sum.inr (eS c i) : Bool ⊕ Fin c.n')).map
        (Sum.elim id y) = toBits d := by
      rw [← hd, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp [hy]
    rw [hsrc] at hm
    have : (fun a => xor (y a) (flipMask (lO c j) (toBits d) a)) =
        glue z (memOf c u (R ++ [⟨q, toBits d, [], G1, []⟩])) := by
      refine eq_glue _ _ _ (fun i => ?_) (fun v => ?_)
      · have : flipMask (lO c j) (toBits d) (ce c.S.n (Mem c) i) = false :=
          flipMask_notMem _ _ _ (fun hm => by
            obtain ⟨a, ha⟩ := List.mem_ofFn.1 hm
            exact mw_ne_ce _ i ha)
        rw [this, Bool.xor_false, hy, glue_ce]
      · by_cases hv : ∃ a : Fin (c.S.outLen j), v = .inr (.inr ⟨j, .inr (.inl a)⟩)
        · obtain ⟨a, rfl⟩ := hv
          have e : flipMask (lO c j) (toBits d)
              (mw c.S.n (.inr (.inr ⟨j, .inr (.inl a)⟩) : Mem c)) = (toBits d).getD a false :=
            flipMask_ofFn (wO c j) (fun a b h => by simpa using wR_inj' c j h) _ a
          rw [e, hy, glue_mw, memOf_last c u R _ j hRl, memOf_last c u R _ j hRl]
          show xor (([] : Bits).getD a false) _ = (toBits d).getD a false
          simp
        · have e : flipMask (lO c j) (toBits d) (mw c.S.n v) = false :=
            flipMask_notMem _ _ _ (fun hm => by
              obtain ⟨a, ha⟩ := List.mem_ofFn.1 hm
              exact hv ⟨a, (mw_inj ha).symm⟩)
          rw [e, Bool.xor_false, hy, glue_mw]
          refine (memOf_update c u R _ _ j hRl v (fun k hk => ?_)).symm
          rcases k with k | k | k
          · rfl
          · exact absurd ⟨k, hk⟩ hv
          · rfl
    rw [← this]
    exact hm
  have res := key (c.S.outLen j) hol (fun d : Qubits (c.S.outLen j) =>
    memOf c u (R ++ [Rec.mk q (toBits d) [] G1 []])) hh
  exact res

end Circuits

section Step

variable (c : Ctx) (hG : c.Good)

/-- The value of the view wires. -/
lemma view_vals (u : Qubits c.S.tape) (h : List (Bits × Bits)) (R : List Rec)
    (z : Qubits c.S.n) (j : ℕ)
    (hQ : ∀ i ≤ j, i < c.m → (lQn c i).map (glue z (memOf c u R)) = (h.getD i ([], [])).1)
    (hO : ∀ i < j, i < c.m → (lOn c i).map (glue z (memOf c u R)) = (h.getD i ([], [])).2)
    (hj : j < c.m) (hl : j < h.length) :
    (vw1 c j).map (glue z (memOf c u R)) = view1 (toBits u) h j := by
  set y := glue z (memOf c u R) with hy
  have h1 : y (wB c true) = true := by rw [hy]; unfold wB; rw [glue_mw]; rfl
  have h0 : y (wB c false) = false := by rw [hy]; unfold wB; rw [glue_mw]; rfl
  have hT : (lT c).map y = toBits u := by
    unfold lT toBits
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp, hy, wT, glue_mw]
    rfl
  have hP : ((List.range j).flatMap fun i => [lQn c i, lOn c i]).map (fun ws => ws.map y) =
      flattenPairs (h.take j) := by
    have e : h.take j = (List.range j).map fun i => h.getD i ([], []) := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      rw [List.getElem_take, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ (by simp at h1; omega)]
    rw [e]
    unfold flattenPairs
    rw [List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun i hi => ?_
    have hi' : i < j := List.mem_range.1 hi
    simp only [List.map_cons, List.map_nil]
    rw [hQ i hi'.le (hi'.trans hj), hO i hi' (hi'.trans hj)]
  unfold vw1 view1
  rw [map_wpack c y h1 h0]
  simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil]
  rw [hT, hP, hQ j le_rfl hj]

lemma view_vals2 (u : Qubits c.S.tape) (h : List (Bits × Bits)) (R : List Rec)
    (z : Qubits c.S.n) (j : ℕ)
    (hQ : ∀ i ≤ j, i < c.m → (lQn c i).map (glue z (memOf c u R)) = (h.getD i ([], [])).1)
    (hO : ∀ i ≤ j, i < c.m → (lOn c i).map (glue z (memOf c u R)) = (h.getD i ([], [])).2)
    (hj : j < c.m) (hl : j < h.length) :
    (vw2 c j).map (glue z (memOf c u R)) = view2 (toBits u) h j := by
  set y := glue z (memOf c u R) with hy
  have h1 : y (wB c true) = true := by rw [hy]; unfold wB; rw [glue_mw]; rfl
  have h0 : y (wB c false) = false := by rw [hy]; unfold wB; rw [glue_mw]; rfl
  have hT : (lT c).map y = toBits u := by
    unfold lT toBits
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp, hy, wT, glue_mw]
    rfl
  have hP : ((List.range (j + 1)).flatMap fun i => [lQn c i, lOn c i]).map
      (fun ws => ws.map y) = flattenPairs (h.take (j + 1)) := by
    have e : h.take (j + 1) = (List.range (j + 1)).map fun i => h.getD i ([], []) := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      rw [List.getElem_take, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ (by simp at h1; omega)]
    rw [e]
    unfold flattenPairs
    rw [List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun i hi => ?_
    have hi' : i ≤ j := by have := List.mem_range.1 hi; omega
    have hi'' : i < c.m := by omega
    simp only [List.map_cons, List.map_nil]
    rw [hQ i hi' hi'', hO i hi' hi'']
  unfold vw2 view2
  rw [map_wpack c y h1 h0]
  simp only [List.map_cons]
  rw [hT, hP]

/-- Reading a register of a record. -/
lemma map_lQ (u : Qubits c.S.tape) (R : List Rec) (z : Qubits c.S.n) (i : Fin c.m)
    (hlen : (R.getD i default).q.length = c.qL i) :
    (lQ c i).map (glue z (memOf c u R)) = (R.getD i default).q := by
  unfold lQ
  rw [List.map_ofFn]
  refine Eq.trans ?_ (ofFn_getD (c.qL i) _ hlen)
  congr 1
  funext a
  simp only [Function.comp, wQ, wR, glue_mw]
  rfl

lemma map_lO (u : Qubits c.S.tape) (R : List Rec) (z : Qubits c.S.n) (i : Fin c.m)
    (hlen : (R.getD i default).o.length = c.S.outLen i) :
    (lO c i).map (glue z (memOf c u R)) = (R.getD i default).o := by
  unfold lO
  rw [List.map_ofFn]
  refine Eq.trans ?_ (ofFn_getD (c.S.outLen i) _ hlen)
  congr 1
  funext a
  simp only [Function.comp, wO, wR, glue_mw]
  rfl

/-- The record of round `i` of the history `h`. -/
def recOf (u : Bits) (h : List (Bits × Bits)) (i : ℕ) : Rec :=
  if hi : i < c.m then
    ⟨(h.getD i ([], [])).1, (h.getD i ([], [])).2,
      pad c.N (c.S.toVerifier i (view2 u h i)),
      vals (inp (view1 u h i)) (c.gs1 ⟨i, hi⟩), vals (inp (view2 u h i)) (c.gs2 ⟨i, hi⟩)⟩
  else default

def recs (u : Bits) (h : List (Bits × Bits)) : List Rec :=
  (List.range h.length).map (recOf c u h)

lemma recs_snoc (u : Bits) (h : List (Bits × Bits)) (p : Bits × Bits) :
    recs c u (h ++ [p]) = recs c u h ++ [recOf c u (h ++ [p]) h.length] := by
  unfold recs
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_singleton]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < h.length := List.mem_range.1 hi
  have e1 : (h ++ [p]).getD i ([], []) = h.getD i ([], []) := List.getD_append _ _ _ _ hi'
  have e2 : (h ++ [p]).take i = h.take i := List.take_append_of_le_length hi'.le
  have e3 : (h ++ [p]).take (i + 1) = h.take (i + 1) := List.take_append_of_le_length hi'
  have v1 : view1 u (h ++ [p]) i = view1 u h i := by unfold view1; rw [e1, e2]
  have v2 : view2 u (h ++ [p]) i = view2 u h i := by unfold view2; rw [e3]
  unfold recOf
  simp only [e1, v1, v2]

lemma recs_getD (u : Bits) (h : List (Bits × Bits)) (i : ℕ) (hi : i < h.length) :
    (recs c u h).getD i default = recOf c u h i := by
  unfold recs
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- The history is well shaped. -/
def Shaped (h : List (Bits × Bits)) : Prop :=
  ∀ i < h.length, (h.getD i ([], [])).1.length = c.qL i ∧
    (h.getD i ([], [])).2.length = c.S.outLen i

include hG in
/-- One round of the new core, on a memory consistent with the history `h`. -/
theorem round_vec (u : Qubits c.S.tape) (h : List (Bits × Bits)) (j : Fin c.m)
    (hj : h.length = j) (hh : Shaped c h) (q : Bits) (hq : q.length = c.qL j)
    (φ : Qubits c.S.n → ℂ) :
    (roundCirc c hG.valid j).unitary *ᵥ
        (loadX (lQ c j) q *ᵥ vec (memOf c u (recs c (toBits u) h)) φ) =
      ∑ d : Qubits (c.S.outLen j),
        vec (memOf c u (recs c (toBits u) (h ++ [(q, toBits d)])))
          (outcomeProj (c.S.stepAt j).outW (toBits d) *ᵥ
            ((c.S.stepAt j).op (c.S.toCore j (view1 (toBits u) (h ++ [(q, [])]) j)) *ᵥ φ)) := by
  set R := recs c (toBits u) h with hR
  have hRl : R.length = j := by rw [hR]; simp [recs, hj]
  set V1 := view1 (toBits u) (h ++ [(q, [])]) j with hV1
  set G1 := vals (inp V1) (c.gs1 j) with hG1
  set x := c.S.toCore j V1 with hx
  set s := c.S.stepAt j with hs
  -- histories with the current round appended
  have hgetq : ∀ o : Bits, ((h ++ [(q, o)]).getD j ([], [])) = (q, o) := by
    intro o
    rw [List.getD_append_right _ _ _ _ (by omega), hj, Nat.sub_self]
    rfl
  have hv1o : ∀ o : Bits, view1 (toBits u) (h ++ [(q, o)]) j = V1 := by
    intro o
    rw [hV1]
    unfold view1
    rw [hgetq, hgetq, List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]
  -- records of earlier rounds
  have hold : ∀ (r : Rec) (i : ℕ), i < j →
      (R ++ [r]).getD i default = recOf c (toBits u) h i := by
    intro r i hi
    rw [List.getD_append _ _ _ _ (by omega), hR, recs_getD c _ _ _ (by omega)]
  have hcur : ∀ r : Rec, (R ++ [r]).getD j default = r := by
    intro r
    rw [List.getD_append_right _ _ _ _ (by omega), hRl, Nat.sub_self]
    rfl
  have hQ : ∀ (r : Rec) (o : Bits), r.q = q → ∀ z : Qubits c.S.n, ∀ i ≤ (j : ℕ), i < c.m →
      (lQn c i).map (glue z (memOf c u (R ++ [r]))) = ((h ++ [(q, o)]).getD i ([], [])).1 := by
    intro r o hr z i hi hm
    unfold lQn
    rw [dif_pos hm]
    rcases lt_or_eq_of_le hi with hlt | heq
    · have e : (R ++ [r]).getD i default = recOf c (toBits u) h i := hold r i hlt
      have e2 : (recOf c (toBits u) h i).q = (h.getD i ([], [])).1 := by
        unfold recOf; rw [dif_pos hm]
      rw [map_lQ c u _ z ⟨i, hm⟩]
      · show ((R ++ [r]).getD i default).q = _
        rw [e, e2, List.getD_append _ _ _ _ (by omega)]
      · show ((R ++ [r]).getD i default).q.length = c.qL i
        rw [e, e2]; exact (hh i (by omega)).1
    · have e : (⟨i, hm⟩ : Fin c.m) = j := Fin.ext heq
      rw [e, map_lQ c u _ z j (by rw [hcur, hr, hq]), hcur, hr, heq, hgetq]
  have hOold : ∀ (r : Rec) (o : Bits), ∀ z : Qubits c.S.n, ∀ i < (j : ℕ), i < c.m →
      (lOn c i).map (glue z (memOf c u (R ++ [r]))) = ((h ++ [(q, o)]).getD i ([], [])).2 := by
    intro r o z i hlt hm
    unfold lOn
    rw [dif_pos hm]
    have e : (R ++ [r]).getD i default = recOf c (toBits u) h i := hold r i hlt
    have e2 : (recOf c (toBits u) h i).o = (h.getD i ([], [])).2 := by
      unfold recOf; rw [dif_pos hm]
    rw [map_lO c u _ z ⟨i, hm⟩]
    · show ((R ++ [r]).getD i default).o = _
      rw [e, e2, List.getD_append _ _ _ _ (by omega)]
    · show ((R ++ [r]).getD i default).o.length = c.S.outLen i
      rw [e, e2]; exact (hh i (by omega)).2
  -- step 0: load the query
  have s0 : loadX (lQ c j) q *ᵥ vec (memOf c u R) φ =
      vec (memOf c u (R ++ [⟨q, [], [], [], []⟩])) φ := by
    rw [← memOf_pad c u R j hRl]
    refine loadX_vec _ _ _ _ _ (fun i => ?_) (fun v => ?_)
    · exact flipMask_notMem _ _ _ (fun hm => by
        obtain ⟨a, ha⟩ := List.mem_ofFn.1 hm
        exact mw_ne_ce _ i ha)
    · by_cases hv : ∃ a : Fin (c.qL j), v = .inr (.inr ⟨j, .inl a⟩)
      · obtain ⟨a, rfl⟩ := hv
        have e : flipMask (lQ c j) q (mw c.S.n (.inr (.inr ⟨j, .inl a⟩) : Mem c)) =
            q.getD a false :=
          flipMask_ofFn (wQ c j) (fun a b h => by simpa using wR_inj' c j h) q a
        rw [e, memOf_last c u R _ j hRl, memOf_last c u R _ j hRl]
        show q.getD a false = xor (([] : Bits).getD a false) (q.getD a false)
        simp
      · have e : flipMask (lQ c j) q (mw c.S.n v) = false :=
          flipMask_notMem _ _ _ (fun hm => by
            obtain ⟨a, ha⟩ := List.mem_ofFn.1 hm
            exact hv ⟨a, (mw_inj ha).symm⟩)
        rw [e, Bool.xor_false]
        refine memOf_update c u R _ _ j hRl v (fun k hk => ?_)
        rcases k with k | k
        · exact absurd ⟨k, hk⟩ hv
        · rfl
  -- step 1: compute the message for the core
  have s1 : (sim1 c j).unitary *ᵥ vec (memOf c u (R ++ [⟨q, [], [], [], []⟩])) φ =
      vec (memOf c u (R ++ [⟨q, [], [], G1, []⟩])) φ := by
    refine maps_vec _ _ _ _ (fun z => ?_)
    set y := glue z (memOf c u (R ++ [⟨q, [], [], [], []⟩])) with hy
    have hzero : ∀ k, y (wG1 c j k) = false := by
      intro k
      rw [hy]; unfold wG1 wR; rw [glue_mw, memOf_last c u R _ j hRl]
      show ([] : Bits).getD k false = false
      simp
    obtain ⟨y', hm, hout, hval⟩ := (ex_sim1 c j).choose_spec.2.2 y hzero
    have hinp : inpOf (vw1 c j).get y = inp V1 := by
      have hv : (vw1 c j).map y = V1 := by
        rw [← hv1o []]
        exact view_vals c u (h ++ [(q, [])]) _ z j (hQ _ [] rfl z) (hOold _ [] z) j.2
          (by simp; omega)
      funext i
      unfold inpOf inp
      rw [← hv]
      split_ifs with hi
      · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
        rfl
      · rw [List.getD_eq_default _ _ (by simp; omega)]
    have : y' = glue z (memOf c u (R ++ [⟨q, [], [], G1, []⟩])) := by
      refine eq_glue _ _ _ (fun i => ?_) (fun v => ?_)
      · rw [hout _ (fun k e => mw_ne_ce _ i e), hy, glue_ce]
      · by_cases hv : ∃ k : Fin (c.gs1 j).length, v = .inr (.inr ⟨j, .inr (.inr (.inr (.inl k)))⟩)
        · obtain ⟨k, rfl⟩ := hv
          have := hval k
          unfold wG1 wR at this
          rw [this, hinp, memOf_last c u R _ j hRl]
          rfl
        · rw [hout (mw c.S.n v) (fun k e => hv ⟨k, (mw_inj e).symm⟩), hy, glue_mw]
          refine memOf_update c u R _ _ j hRl v (fun k hk => ?_)
          rcases k with k | k | k | k | k
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨k, hk⟩ hv
          · rfl
    rw [← this]
    exact hm
  -- step 2: write it into the core
  have s2 : (load1 c hG.valid j).unitary *ᵥ vec (memOf c u (R ++ [⟨q, [], [], G1, []⟩])) φ =
      vec (memOf c u (R ++ [⟨q, [], [], G1, []⟩])) (loadX s.inW x *ᵥ φ) := by
    have hperm : loadX s.inW x *ᵥ φ = fun z => φ (fun a => xor (z a) (flipMask s.inW x a)) := by
      funext z; rw [loadX_mulVec]
    rw [hperm]
    refine maps_vec_perm _ _ _ (fun z => fun a => xor (z a) (flipMask s.inW x a))
      (fun z => by funext a; simp) (fun z => ?_)
    set y := glue z (memOf c u (R ++ [⟨q, [], [], G1, []⟩])) with hy
    have hm := (ex_load1 c hG.valid j).choose_spec.2.2 y
    have hsrc : ((c.ps1 j).map (src1 c j)).map (Sum.elim id y) =
        List.ofFn (fun i : Fin s.inW.length => x.getD i false) := by
      have hlenV : V1.length = len1 c.S c.qL j := by
        rw [← len_vw1 c j j.2, ← hv1o []]
        rw [← view_vals c u (h ++ [(q, [])]) (R ++ [⟨q, [], [], [], []⟩]) z j
          (hQ _ [] rfl z) (hOold _ [] z) j.2 (by simp; omega), List.length_map]
      rw [hx, hs, ← hG.ev1 j V1 hlenV, List.map_map]
      refine List.map_congr_left fun p hp => ?_
      have hp' := hG.lt1 j p hp
      simp only [Function.comp, src1, dif_pos hp', Sum.elim_inr]
      rw [hy]; unfold wG1 wR; rw [glue_mw, memOf_last c u R _ j hRl]
      rfl
    rw [hsrc] at hm
    have : (fun a => xor (y a) (flipMask (s.inW.map (eS c))
          (List.ofFn (fun i : Fin s.inW.length => x.getD i false)) a)) =
        glue (fun a => xor (z a) (flipMask s.inW x a))
          (memOf c u (R ++ [⟨q, [], [], G1, []⟩])) := by
      have e1 : List.ofFn (fun i : Fin s.inW.length => x.getD i false) =
          List.ofFn (fun i : Fin (s.inW.map (eS c)).length => x.getD i false) :=
        List.ofFn_congr (by simp) _
      refine eq_glue _ _ _ (fun i => ?_) (fun v => ?_)
      · rw [flipMask_map, flipMask_truncate, hy, glue_ce]
      · have : flipMask (s.inW.map (eS c))
            (List.ofFn (fun i : Fin s.inW.length => x.getD i false)) (mw c.S.n v) = false :=
          flipMask_notMem _ _ _ (fun hm => by
            obtain ⟨i, _, hi⟩ := List.mem_map.1 hm
            exact mw_ne_ce _ i hi.symm)
        rw [this, Bool.xor_false, hy, glue_mw]
    rw [← this]
    exact hm
  -- step 3: the core circuit
  have s3 : Circuit.unitary (s.circ.map (shiftGate (eS c))) *ᵥ
        vec (memOf c u (R ++ [⟨q, [], [], G1, []⟩])) (loadX s.inW x *ᵥ φ) =
      vec (memOf c u (R ++ [⟨q, [], [], G1, []⟩])) (s.op x *ᵥ φ) := by
    unfold vec
    rw [shift_lift, Matrix.mulVec_mulVec]
    rfl
  set ψ := s.op x *ᵥ φ with hψ
  have s4 := copyO_vec c u R q G1 j hRl ψ
  -- steps 5 and 6: compute and write the answer
  have s56 : ∀ (d : Qubits (c.S.outLen j)) (χ : Qubits c.S.n → ℂ),
      (copyA c j).unitary *ᵥ ((sim2 c j).unitary *ᵥ
        vec (memOf c u (R ++ [⟨q, toBits d, [], G1, []⟩])) χ) =
      vec (memOf c u (recs c (toBits u) (h ++ [(q, toBits d)]))) χ := by
    intro d χ
    set h' := h ++ [(q, toBits d)] with hh'
    set V2 := view2 (toBits u) h' j with hV2
    set G2 := vals (inp V2) (c.gs2 j) with hG2
    set A := pad c.N (c.S.toVerifier j V2) with hA
    have hAlen : A.length = c.N := length_pad (hG.lenA _ _)
    have hrec : recs c (toBits u) h' = R ++ [⟨q, toBits d, A, G1, G2⟩] := by
      rw [hh', recs_snoc, ← hR, ← hh', hj]
      congr 1
      unfold recOf
      rw [dif_pos j.2]
      simp only [Fin.eta]
      rw [hh', hgetq, hv1o, ← hh']
    have hOall : ∀ (r : Rec), r.o = toBits d → ∀ z : Qubits c.S.n, ∀ i ≤ (j : ℕ), i < c.m →
        (lOn c i).map (glue z (memOf c u (R ++ [r]))) = (h'.getD i ([], [])).2 := by
      intro r hr z i hi hm
      rcases lt_or_eq_of_le hi with hlt | heq
      · exact hOold r (toBits d) z i hlt hm
      · have e : (⟨i, hm⟩ : Fin c.m) = j := Fin.ext heq
        unfold lOn
        rw [dif_pos hm, e, map_lO c u _ z j (by rw [hcur, hr]; simp [toBits]), hcur, hr, heq,
          hh', hgetq]
    have hv2 : ∀ (r : Rec), r.q = q → r.o = toBits d → ∀ z : Qubits c.S.n,
        (vw2 c j).map (glue z (memOf c u (R ++ [r]))) = V2 := by
      intro r hr1 hr2 z
      exact view_vals2 c u h' _ z j (hQ _ (toBits d) hr1 z) (hOall _ hr2 z) j.2
        (by simp [hh']; omega)
    have s5 : (sim2 c j).unitary *ᵥ vec (memOf c u (R ++ [⟨q, toBits d, [], G1, []⟩])) χ =
        vec (memOf c u (R ++ [⟨q, toBits d, [], G1, G2⟩])) χ := by
      refine maps_vec _ _ _ _ (fun z => ?_)
      set y := glue z (memOf c u (R ++ [⟨q, toBits d, [], G1, []⟩])) with hy
      have hzero : ∀ k, y (wG2 c j k) = false := by
        intro k
        rw [hy]; unfold wG2 wR; rw [glue_mw, memOf_last c u R _ j hRl]
        show ([] : Bits).getD k false = false
        simp
      obtain ⟨y', hm, hout, hval⟩ := (ex_sim2 c j).choose_spec.2.2 y hzero
      have hinp : inpOf (vw2 c j).get y = inp V2 := by
        have hv : (vw2 c j).map y = V2 := hv2 _ rfl rfl z
        funext i
        unfold inpOf inp
        rw [← hv]
        split_ifs with hi
        · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
          rfl
        · rw [List.getD_eq_default _ _ (by simp; omega)]
      have : y' = glue z (memOf c u (R ++ [⟨q, toBits d, [], G1, G2⟩])) := by
        refine eq_glue _ _ _ (fun i => ?_) (fun v => ?_)
        · rw [hout _ (fun k e => mw_ne_ce _ i e), hy, glue_ce]
        · by_cases hv : ∃ k : Fin (c.gs2 j).length,
              v = .inr (.inr ⟨j, .inr (.inr (.inr (.inr k)))⟩)
          · obtain ⟨k, rfl⟩ := hv
            have := hval k
            unfold wG2 wR at this
            rw [this, hinp, memOf_last c u R _ j hRl]
            rfl
          · rw [hout (mw c.S.n v) (fun k e => hv ⟨k, (mw_inj e).symm⟩), hy, glue_mw]
            refine memOf_update c u R _ _ j hRl v (fun k hk => ?_)
            rcases k with k | k | k | k | k
            · rfl
            · rfl
            · rfl
            · rfl
            · exact absurd ⟨k, hk⟩ hv
      rw [← this]
      exact hm
    have s6 : (copyA c j).unitary *ᵥ vec (memOf c u (R ++ [⟨q, toBits d, [], G1, G2⟩])) χ =
        vec (memOf c u (R ++ [⟨q, toBits d, A, G1, G2⟩])) χ := by
      refine maps_vec _ _ _ _ (fun z => ?_)
      set y := glue z (memOf c u (R ++ [⟨q, toBits d, [], G1, G2⟩])) with hy
      have hm := (ex_copyA c j).choose_spec.2.2 y
      have hsrc : ((c.ps2 j).map (src2 c j)).map (Sum.elim id y) = A := by
        have hlenV : V2.length = len2 c.S c.qL j := by
          rw [← len_vw2 c j j.2, ← hv2 ⟨q, toBits d, [], G1, G2⟩ rfl rfl z, List.length_map]
        rw [hA, ← hG.ev2 j V2 hlenV, List.map_map]
        refine List.map_congr_left fun p hp => ?_
        have hp' := hG.lt2 j p hp
        simp only [Function.comp, src2, dif_pos hp', Sum.elim_inr]
        rw [hy]; unfold wG2 wR; rw [glue_mw, memOf_last c u R _ j hRl]
        rfl
      rw [hsrc] at hm
      have : (fun a => xor (y a) (flipMask (lA c j) A a)) =
          glue z (memOf c u (R ++ [⟨q, toBits d, A, G1, G2⟩])) := by
        refine eq_glue _ _ _ (fun i => ?_) (fun v => ?_)
        · have : flipMask (lA c j) A (ce c.S.n (Mem c) i) = false :=
            flipMask_notMem _ _ _ (fun hm => by
              obtain ⟨a, ha⟩ := List.mem_ofFn.1 hm
              exact mw_ne_ce _ i ha)
          rw [this, Bool.xor_false, hy, glue_ce]
        · by_cases hv : ∃ a : Fin c.N, v = .inr (.inr ⟨j, .inr (.inr (.inl a))⟩)
          · obtain ⟨a, rfl⟩ := hv
            have e : flipMask (lA c j) A
                (mw c.S.n (.inr (.inr ⟨j, .inr (.inr (.inl a))⟩) : Mem c)) = A.getD a false :=
              flipMask_ofFn (wA c j) (fun a b h => by simpa using wR_inj' c j h) _ a
            rw [e, hy, glue_mw, memOf_last c u R _ j hRl, memOf_last c u R _ j hRl]
            show xor (([] : Bits).getD a false) _ = A.getD a false
            simp
          · have e : flipMask (lA c j) A (mw c.S.n v) = false :=
              flipMask_notMem _ _ _ (fun hm => by
                obtain ⟨a, ha⟩ := List.mem_ofFn.1 hm
                exact hv ⟨a, (mw_inj ha).symm⟩)
            rw [e, Bool.xor_false, hy, glue_mw]
            refine (memOf_update c u R _ _ j hRl v (fun k hk => ?_)).symm
            rcases k with k | k | k | k | k
            · rfl
            · rfl
            · exact absurd ⟨k, hk⟩ hv
            · rfl
            · rfl
      rw [← this]
      exact hm
    rw [s5, s6, hrec]
  -- assemble
  unfold roundCirc
  simp only [unitary_append, ← Matrix.mulVec_mulVec]
  rw [s0, s1, s2, s3, hs, s4]
  simp only [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun d _ => s56 d _

end Step

end TightPQRepetition.Main.Dev.T51N
end

section
set_option autoImplicit false

/-! The purification of a prover into the normal form of the proof of Theorem 5.1. -/

namespace TightPQRepetition.Main.Dev.T51N

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
open TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Prob

/-! ## Runs of the original prover -/

lemma run_facts (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (qL : ℕ → ℕ) (m : ℕ)
    (hq : ∀ j as, j < m → (query j as).length = qL j) (cs : List Bits) (hcs : cs.length ≤ m) :
    (S.run query u cs).hist.length = cs.length ∧
    (S.run query u cs).answers.length = cs.length ∧
    (S.run query u cs).hist.map Prod.snd = cs ∧
    ∀ i < cs.length, ((S.run query u cs).hist.getD i ([], [])).1.length = qL i := by
  induction cs using List.reverseRecOn with
  | nil => simp [Strategy.run]
  | append_singleton l a ih =>
    have hl : l.length < m := by simp at hcs; omega
    obtain ⟨h1, h2, h3, h4⟩ := ih hl.le
    rw [run_append]
    simp only [Strategy.runStep]
    refine ⟨by simp [h1], by simp [h2], by simp [h3], fun i hi => ?_⟩
    have hi' : i < l.length + 1 := by simpa using hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with h | h
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact h4 i h
    · rw [List.getD_append_right _ _ _ _ (by omega), h, h1, Nat.sub_self]
      exact hq _ _ (by omega)

lemma length_outcomeList (S : Strategy) {k : ℕ} (cs : S.Outcomes k) :
    (S.outcomeList cs).length = k := by simp [Strategy.outcomeList]

lemma shaped_run (c : Ctx) (query : ℕ → List Bits → Bits)
    (hq : ∀ j as, j < c.m → (query j as).length = c.qL j) (u : Bits) (k : ℕ) (hk : k ≤ c.m)
    (cs : c.S.Outcomes k) :
    Shaped c (c.S.run query u (c.S.outcomeList cs)).hist := by
  obtain ⟨h1, _, h3, h4⟩ := run_facts c.S query u c.qL c.m hq (c.S.outcomeList cs)
    (by rw [length_outcomeList]; exact hk)
  rw [length_outcomeList] at h1
  intro i hi
  have hik : i < k := by omega
  refine ⟨h4 i (by rw [length_outcomeList]; exact hik), ?_⟩
  have : ((c.S.run query u (c.S.outcomeList cs)).hist.getD i ([], [])).2
      = (c.S.outcomeList cs).getD i [] := by
    have e := congrArg (fun l => l.getD i []) h3
    rw [← e, List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  rw [this, List.getD_eq_getElem _ _ (by rw [length_outcomeList]; exact hik)]
  simp [Strategy.outcomeList, toBits]

/-! ## Reading the answer register -/

lemma map_lA (c : Ctx) (u : Qubits c.S.tape) (R : List Rec) (z : Qubits c.S.n) (i : Fin c.m)
    (hlen : (R.getD i default).a.length = c.N) :
    (lA c i).map (glue z (memOf c u R)) = (R.getD i default).a := by
  unfold lA
  rw [List.map_ofFn]
  refine Eq.trans ?_ (ofFn_getD c.N _ hlen)
  congr 1
  funext a
  simp only [Function.comp, wA, wR, glue_mw]
  rfl

lemma newS_toCore (c : Ctx) (hS : c.S.Valid) (j : ℕ) (v : Bits) :
    (newS c hS).toCore j v = (unpack v).getLastD [] := rfl

lemma newS_toVerifier (c : Ctx) (hS : c.S.Valid) (j : ℕ) (v : Bits) :
    (newS c hS).toVerifier j v = (unpack v).getLastD [] := rfl

/-! ## The invariant -/

section Run

variable (c : Ctx) (hG : c.Good) (query : ℕ → List Bits → Bits)
  (hq : ∀ j as, j < c.m → (query j as).length = c.qL j)
  (hc : ∀ j as, query j (as.map (pad c.N)) = query j as)

/-- The branch of the new state that belongs to the tape `u` and the run `st` of the old prover. -/
noncomputable def branch (u : Qubits c.S.tape) (st : RunState c.S.n) (as : List Bits) :
    Qubits c.n' → ℂ :=
  if st.answers.map (pad c.N) = as then
    vec (memOf c u (recs c (toBits u) st.hist)) (uni c • (st.ket : Qubits c.S.n → ℂ))
  else 0

include hG hq hc in
lemma branch_step (u : Qubits c.S.tape) (st : RunState c.S.n) (as0 : List Bits) (a : Bits)
    (j : Fin c.m) (hh : st.hist.length = j) (ha : st.answers.length = j)
    (has : as0.length = j) (hs : Shaped c st.hist) :
    outcomeProj (lA c j) a *ᵥ ((roundStep c hG.valid j).op (query j as0) *ᵥ
        branch c u st as0) =
      ∑ d : Qubits (c.S.outLen j),
        branch c u (c.S.runStep query (toBits u) st (toBits d)) (as0 ++ [a]) := by
  have hsnoc : ∀ (d : Qubits (c.S.outLen j)),
      (c.S.runStep query (toBits u) st (toBits d)).answers.map (pad c.N) = as0 ++ [a] ↔
        st.answers.map (pad c.N) = as0 ∧
          pad c.N (c.S.toVerifier j (view2 (toBits u)
            (st.hist ++ [(query j st.answers, toBits d)]) j)) = a := by
    intro d
    have e : (c.S.runStep query (toBits u) st (toBits d)).answers =
        st.answers ++ [c.S.toVerifier j (view2 (toBits u)
          (st.hist ++ [(query j st.answers, toBits d)]) j)] := by
      simp only [Strategy.runStep, hh]
      congr 3
      unfold view2 controllerView
      rw [List.take_of_length_le (by simp; omega)]
    rw [e, List.map_append, List.map_singleton]
    constructor
    · intro h
      have := List.append_inj h (by simp [ha, has])
      exact ⟨this.1, by simpa using this.2⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  by_cases hcomp : st.answers.map (pad c.N) = as0
  swap
  · have z : ∀ d : Qubits (c.S.outLen j),
        branch c u (c.S.runStep query (toBits u) st (toBits d)) (as0 ++ [a]) = 0 :=
      fun d => if_neg (fun h => hcomp ((hsnoc d).1 h).1)
    simp only [z, Finset.sum_const_zero]
    unfold branch
    rw [if_neg hcomp, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hquery : query j as0 = query j st.answers := by rw [← hcomp, hc]
  set q := query j st.answers with hqdef
  have hqlen : q.length = c.qL j := hq _ _ j.2
  have hr := round_vec c hG (u := u) (h := st.hist) j hh hs q hqlen
    (uni c • (st.ket : Qubits c.S.n → ℂ))
  have hop : (roundStep c hG.valid j).op q =
      (roundCirc c hG.valid j).unitary * loadX (lQ c j) q := rfl
  unfold branch
  rw [if_pos hcomp, hquery, hop, ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  set h' := st.hist ++ [(q, toBits d)] with hh'
  have hlast : (recs c (toBits u) h').getD j default = recOf c (toBits u) h' j :=
    recs_getD c _ _ _ (by simp [hh']; omega)
  have hrecA : (recOf c (toBits u) h' j).a =
      pad c.N (c.S.toVerifier j (view2 (toBits u) h' j)) := by
    unfold recOf; rw [dif_pos j.2]
  have hread : ∀ z : Qubits c.S.n, (lA c j).map (glue z (memOf c u (recs c (toBits u) h'))) =
      pad c.N (c.S.toVerifier j (view2 (toBits u) h' j)) := by
    intro z
    rw [map_lA c u _ z j (by rw [hlast, hrecA]; exact length_pad (hG.lenA _ _)), hlast, hrecA]
  rw [outcome_vec _ a _ _ _ hread]
  have hx : view1 (toBits u) (st.hist ++ [(q, [])]) j =
      pack (controllerView (toBits u) st.hist ++ [q]) := by
    unfold view1 controllerView
    rw [List.take_left' hh, List.getD_append_right _ _ _ _ (by omega), hh, Nat.sub_self]
    rfl
  have hket : (outcomeProj (c.S.stepAt j).outW (toBits d) *ᵥ
        ((c.S.stepAt j).op (c.S.toCore j (view1 (toBits u) (st.hist ++ [(q, [])]) j)) *ᵥ
          (uni c • (st.ket : Qubits c.S.n → ℂ)))) =
      uni c • ((c.S.runStep query (toBits u) st (toBits d)).ket : Qubits c.S.n → ℂ) := by
    have e : ((c.S.runStep query (toBits u) st (toBits d)).ket : Qubits c.S.n → ℂ) =
        (outcomeProj (c.S.stepAt j).outW (toBits d) *
          (c.S.stepAt j).op (c.S.toCore j (pack (controllerView (toBits u) st.hist ++ [q])))) *ᵥ
          (st.ket : Qubits c.S.n → ℂ) := by
      simp only [Strategy.runStep, hh, ← hqdef]
      rfl
    rw [e, hx, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec_smul]
  have hhist : (c.S.runStep query (toBits u) st (toBits d)).hist = h' := by
    simp only [Strategy.runStep, hh, ← hqdef, hh']
  rw [hket, hhist]
  refine if_congr ?_ rfl rfl
  rw [hsnoc]
  simp only [hcomp, true_and, hh']

lemma run_outcome_snoc {k : ℕ} (u : Bits) (cs : c.S.Outcomes k) (d : Qubits (c.S.outLen k))
    (f : c.S.Outcomes (k + 1))
    (hf : f = Fin.snocEquiv (fun j : Fin (k + 1) => Qubits (c.S.outLen j)) (d, cs)) :
    c.S.run query u (c.S.outcomeList f) =
      c.S.runStep query u (c.S.run query u (c.S.outcomeList cs)) (toBits d) := by
  have : c.S.outcomeList f = c.S.outcomeList cs ++ [toBits d] := by
    rw [outcomeList_snoc]
    have h1 : (fun j : Fin k => f j.castSucc) = cs := by
      funext j; simp [hf, Fin.snocEquiv]
    have h2 : f (Fin.last k) = d := by simp [hf, Fin.snocEquiv]
    rw [h1, h2]
  rw [this, run_append]

include hG hq hc in
theorem invariant (as : List Bits) (has : as.length ≤ c.m) :
    ((newS c hG.valid).run query [] as).answers = as ∧
    ((newS c hG.valid).run query [] as).hist.length = as.length ∧
    (((newS c hG.valid).run query [] as).ket : Qubits c.n' → ℂ) =
      ∑ u : Qubits c.S.tape, ∑ cs : c.S.Outcomes as.length,
        branch c u (c.S.run query (toBits u) (c.S.outcomeList cs)) as ∧
    ∀ (u : Qubits c.S.tape) (cs : c.S.Outcomes as.length),
      (c.S.run query (toBits u) (c.S.outcomeList cs)).answers.map (pad c.N) = as →
        (c.S.run query (toBits u) (c.S.outcomeList cs)).hist.map Prod.fst =
          ((newS c hG.valid).run query [] as).hist.map Prod.fst := by
  induction as using List.reverseRecOn with
  | nil =>
    have e0 : ∀ cs : c.S.Outcomes 0, c.S.outcomeList cs = [] := fun cs => by
      simp [Strategy.outcomeList]
    have er : ∀ u : Bits, c.S.run query u [] = ⟨c.S.init, [], []⟩ := fun u => rfl
    refine ⟨rfl, rfl, ?_, fun u cs _ => ?_⟩
    · show (∑ u : Qubits c.S.tape,
          vec (memOf c u []) (uni c • (c.S.init : Qubits c.S.n → ℂ))) = _
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [List.length_nil]
      rw [Fintype.sum_unique, e0, er]
      unfold branch
      rw [if_pos (by simp)]
      rfl
    · simp only [List.length_nil] at cs ⊢
      rw [e0, er]
      rfl
  | append_singleton as0 a ih =>
    have hlt : as0.length < c.m := by simp at has; omega
    obtain ⟨i1, i2, i3, i4⟩ := ih hlt.le
    set j : Fin c.m := ⟨as0.length, hlt⟩ with hj
    set st := (newS c hG.valid).run query [] as0 with hst
    have hxq : (newS c hG.valid).toCore st.hist.length
        (pack (controllerView [] st.hist ++ [query st.hist.length st.answers])) =
          query j as0 := by
      rw [newS_toCore, unpack_pack, i2, i1]
      simp
      rfl
    have hstep : (newS c hG.valid).stepAt st.hist.length = roundStep c hG.valid j := by
      rw [i2]; exact stepAt_newS c hG.valid _ hlt
    have hrun : (newS c hG.valid).run query [] (as0 ++ [a]) =
        (newS c hG.valid).runStep query [] st a := run_append _ _ _ _ _
    have hans : ((newS c hG.valid).run query [] (as0 ++ [a])).answers = as0 ++ [a] := by
      rw [hrun]
      simp only [Strategy.runStep, i1]
      congr 2
      rw [newS_toVerifier, unpack_pack]
      have : controllerView ([] : Bits) (st.hist ++ [(query st.hist.length as0, a)]) =
          ([] :: (flattenPairs st.hist ++ [query st.hist.length as0])) ++ [a] := by
        simp [controllerView, flattenPairs]
      rw [this, List.getLastD_concat]
    have hhist : ((newS c hG.valid).run query [] (as0 ++ [a])).hist =
        st.hist ++ [(query j as0, a)] := by
      rw [hrun]
      simp only [Strategy.runStep, i2, i1]
      rfl
    have hlen : (as0 ++ [a]).length = as0.length + 1 := by simp
    have facts : ∀ (u : Qubits c.S.tape) (cs : c.S.Outcomes as0.length),
        (c.S.run query (toBits u) (c.S.outcomeList cs)).hist.length = j ∧
        (c.S.run query (toBits u) (c.S.outcomeList cs)).answers.length = j := by
      intro u cs
      obtain ⟨h1, h2, _⟩ := run_facts c.S query (toBits u) c.qL c.m hq (c.S.outcomeList cs)
        (by rw [length_outcomeList]; exact hlt.le)
      rw [length_outcomeList] at h1 h2
      exact ⟨h1, h2⟩
    have key : (((newS c hG.valid).run query [] (as0 ++ [a])).ket : Qubits c.n' → ℂ) =
        ∑ u : Qubits c.S.tape, ∑ cs : c.S.Outcomes (as0.length + 1),
          branch c u (c.S.run query (toBits u) (c.S.outcomeList cs)) (as0 ++ [a]) := by
      have e : (((newS c hG.valid).run query [] (as0 ++ [a])).ket : Qubits c.n' → ℂ) =
          outcomeProj (lA c j) a *ᵥ ((roundStep c hG.valid j).op (query j as0) *ᵥ
            (st.ket : Qubits c.n' → ℂ)) := by
        rw [hrun]
        simp only [Strategy.runStep]
        rw [hxq, hstep]
        exact (Matrix.mulVec_mulVec _ _ _).symm
      rw [e, i3]
      simp only [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Equiv.sum_comp
        (Fin.snocEquiv (fun i : Fin (as0.length + 1) => Qubits (c.S.outLen i))),
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun cs _ => ?_
      refine (branch_step c hG query hq hc u _ as0 a j (facts u cs).1 (facts u cs).2 rfl
        (shaped_run c query hq _ _ hlt.le cs)).trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [run_outcome_snoc c query (toBits u) cs d _ rfl]
    have hfst : ∀ (u : Qubits c.S.tape) (cs : c.S.Outcomes (as0.length + 1)),
        (c.S.run query (toBits u) (c.S.outcomeList cs)).answers.map (pad c.N) = as0 ++ [a] →
          (c.S.run query (toBits u) (c.S.outcomeList cs)).hist.map Prod.fst =
            ((newS c hG.valid).run query [] (as0 ++ [a])).hist.map Prod.fst := by
      intro u cs h
      obtain ⟨⟨d, cs0⟩, rfl⟩ :=
        (Fin.snocEquiv (fun i : Fin (as0.length + 1) => Qubits (c.S.outLen i))).surjective cs
      rw [run_outcome_snoc c query (toBits u) cs0 d _ rfl] at h ⊢
      rw [hhist]
      set R := c.S.run query (toBits u) (c.S.outcomeList cs0) with hR
      have hRl := (facts u cs0)
      rw [← hR] at hRl
      have h0 : R.answers.map (pad c.N) = as0 := by
        simp only [Strategy.runStep, List.map_append, List.map_singleton] at h
        exact (List.append_inj h (by rw [List.length_map, hRl.2])).1
      have hfst0 := i4 u cs0 h0
      rw [← hR] at hfst0
      have hqq : query j as0 = query R.hist.length R.answers := by
        rw [hRl.1, ← h0, hc]
      simp only [Strategy.runStep, List.map_append, List.map_singleton]
      rw [hfst0, hqq]
    have conv : ∀ (n : ℕ) (hn : n = as0.length + 1),
        ((((newS c hG.valid).run query [] (as0 ++ [a])).ket : Qubits c.n' → ℂ) =
          ∑ u : Qubits c.S.tape, ∑ cs : c.S.Outcomes n,
            branch c u (c.S.run query (toBits u) (c.S.outcomeList cs)) (as0 ++ [a])) ∧
        ∀ (u : Qubits c.S.tape) (cs : c.S.Outcomes n),
          (c.S.run query (toBits u) (c.S.outcomeList cs)).answers.map (pad c.N) = as0 ++ [a] →
            (c.S.run query (toBits u) (c.S.outcomeList cs)).hist.map Prod.fst =
              ((newS c hG.valid).run query [] (as0 ++ [a])).hist.map Prod.fst := by
      intro n hn
      subst hn
      exact ⟨key, hfst⟩
    refine ⟨hans, ?_, (conv _ hlen).1, (conv _ hlen).2⟩
    rw [hhist, hlen, List.length_append, i2]
    rfl

end Run

/-! ## Probabilities -/

lemma norm_sq_uni (c : Ctx) : ‖uni c‖ ^ 2 = ((2 : ℝ) ^ c.S.tape)⁻¹ := by
  unfold uni
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt (by norm_num)]

lemma sum_smul_sq (c : Ctx) (ψ : EuclideanSpace ℂ (Qubits c.S.n)) :
    ∑ z, ‖(uni c • (ψ : Qubits c.S.n → ℂ)) z‖ ^ 2 = ((2 : ℝ) ^ c.S.tape)⁻¹ * ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_sq_uni]

lemma memOf_tape (c : Ctx) (u u' : Qubits c.S.tape) (R R' : List Rec)
    (h : memOf c u R = memOf c u' R') : u = u' :=
  funext fun i => congrFun h (.inl i)

lemma norm_initVec (c : Ctx) (h : IsState c.S.init) : ‖initVec c‖ = 1 := by
  have h1 : ‖initVec c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have := norm_sq_sum_vec (k := c.S.n) (Mem := Mem c) (fun u : Qubits c.S.tape => memOf c u [])
      (fun _ => uni c • (c.S.init : Qubits c.S.n → ℂ)) (fun _ => True)
      (fun i j _ _ h => memOf_tape c i j [] [] h)
    simp only [if_true] at this
    have e : ∀ y, (initVec c) y = ∑ u : Qubits c.S.tape,
        vec (memOf c u []) (uni c • (c.S.init : Qubits c.S.n → ℂ)) y := by
      intro y
      show (∑ u : Qubits c.S.tape,
        vec (memOf c u []) (uni c • (c.S.init : Qubits c.S.n → ℂ))) y = _
      rw [Finset.sum_apply]
    simp only [e]
    rw [this]
    have hi : ‖c.S.init‖ = 1 := h
    simp only [sum_smul_sq, hi]
    simp [Qubits]
  have := norm_nonneg (initVec c)
  nlinarith

open Classical in
theorem sum_final (c : Ctx) (hG : c.Good) (query : ℕ → List Bits → Bits)
    (hq : ∀ j as, j < c.m → (query j as).length = c.qL j)
    (hc : ∀ j as, query j (as.map (pad c.N)) = query j as)
    (P : List (Bits × Bits) → Prop)
    (hP : ∀ τ : List (Bits × Bits), P (τ.map (Prod.map id (pad c.N))) ↔ P τ) :
    (∑ f : (newS c hG.valid).Outcomes c.m,
      if P (transcriptOf ((newS c hG.valid).run query [] ((newS c hG.valid).outcomeList f))) then
        ‖((newS c hG.valid).run query [] ((newS c hG.valid).outcomeList f)).ket‖ ^ 2 else 0) =
    ∑ u : Qubits c.S.tape, ((2 : ℝ) ^ c.S.tape)⁻¹ * ∑ cs : c.S.Outcomes c.m,
      if P (transcriptOf (c.S.run query (toBits u) (c.S.outcomeList cs))) then
        ‖(c.S.run query (toBits u) (c.S.outcomeList cs)).ket‖ ^ 2 else 0 := by
  set W := newS c hG.valid with hW
  set R := fun (p : Qubits c.S.tape × c.S.Outcomes c.m) =>
    c.S.run query (toBits p.1) (c.S.outcomeList p.2) with hR
  have hlenf : ∀ f : W.Outcomes c.m, (W.outcomeList f).length = c.m := fun f =>
    length_outcomeList W f
  have houtLen : ∀ i : Fin c.m, W.outLen i = c.N := by
    intro i
    unfold Strategy.outLen
    rw [hW, stepAt_newS c hG.valid i i.2]
    show (List.ofFn (wA c i)).length = c.N
    exact List.length_ofFn
  have facts : ∀ p, (R p).hist.length = c.m ∧ (R p).answers.length = c.m ∧
      (R p).hist.map Prod.snd = c.S.outcomeList p.2 := by
    intro p
    obtain ⟨h1, h2, h3, _⟩ := run_facts c.S query (toBits p.1) c.qL c.m hq (c.S.outcomeList p.2)
      (by rw [length_outcomeList])
    rw [length_outcomeList] at h1 h2
    exact ⟨h1, h2, h3⟩
  have inv : ∀ f : W.Outcomes c.m,
      (W.run query [] (W.outcomeList f)).answers = W.outcomeList f ∧
      (((W.run query [] (W.outcomeList f)).ket : Qubits c.n' → ℂ) =
        ∑ p, branch c p.1 (R p) (W.outcomeList f)) ∧
      ∀ p, (R p).answers.map (pad c.N) = W.outcomeList f →
        (R p).hist.map Prod.fst = (W.run query [] (W.outcomeList f)).hist.map Prod.fst := by
    intro f
    obtain ⟨i1, _, i3, i4⟩ := invariant c hG query hq hc (W.outcomeList f) (hlenf f).le
    have conv : ∀ (n : ℕ), n = c.m →
        (((W.run query [] (W.outcomeList f)).ket : Qubits c.n' → ℂ) =
          ∑ u : Qubits c.S.tape, ∑ cs : c.S.Outcomes n,
            branch c u (c.S.run query (toBits u) (c.S.outcomeList cs)) (W.outcomeList f)) →
        (∀ (u : Qubits c.S.tape) (cs : c.S.Outcomes n),
          (c.S.run query (toBits u) (c.S.outcomeList cs)).answers.map (pad c.N) =
              W.outcomeList f →
            (c.S.run query (toBits u) (c.S.outcomeList cs)).hist.map Prod.fst =
              (W.run query [] (W.outcomeList f)).hist.map Prod.fst) →
        (((W.run query [] (W.outcomeList f)).ket : Qubits c.n' → ℂ) =
          ∑ p, branch c p.1 (R p) (W.outcomeList f)) ∧
        ∀ p, (R p).answers.map (pad c.N) = W.outcomeList f →
          (R p).hist.map Prod.fst = (W.run query [] (W.outcomeList f)).hist.map Prod.fst := by
      intro n hn h1 h2
      subst hn
      exact ⟨h1.trans (Fintype.sum_prod_type
        (fun p => branch c p.1 (R p) (W.outcomeList f))).symm, fun p => h2 p.1 p.2⟩
    exact ⟨i1, conv _ (hlenf f) i3 i4⟩
  have hinj : ∀ (f : W.Outcomes c.m) (p p'), (R p).answers.map (pad c.N) = W.outcomeList f →
      (R p').answers.map (pad c.N) = W.outcomeList f →
      memOf c p.1 (recs c (toBits p.1) (R p).hist) =
        memOf c p'.1 (recs c (toBits p'.1) (R p').hist) → p = p' := by
    intro f p p' _ _ h
    refine Prod.ext (memOf_tape c _ _ _ _ h) ?_
    funext i
    refine funext fun b => ?_
    have key : ∀ p : Qubits c.S.tape × c.S.Outcomes c.m,
        memOf c p.1 (recs c (toBits p.1) (R p).hist) (.inr (.inr ⟨i, .inr (.inl b)⟩))
          = p.2 i b := by
      intro p
      obtain ⟨h1, _, h3⟩ := facts p
      show ((recs c (toBits p.1) (R p).hist).getD i default).o.getD b false = _
      rw [recs_getD c _ _ _ (by omega)]
      unfold recOf
      rw [dif_pos i.2]
      have e : ((R p).hist.getD i ([], [])).2 = toBits (p.2 i) := by
        have hi : (i : ℕ) < (R p).hist.length := by omega
        have e := congrArg (fun l => l.getD i []) h3
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map] at e
        rw [List.getD_eq_getElem _ _ hi, e,
          List.getD_eq_getElem _ _ (by rw [length_outcomeList]; exact i.2)]
        simp [Strategy.outcomeList]
      show ((R p).hist.getD i ([], [])).2.getD b false = _
      rw [e]
      exact getD_toBits (p.2 i) b
    have := congrFun h (.inr (.inr ⟨i, .inr (.inl b)⟩))
    rwa [key, key] at this
  have hnorm : ∀ f : W.Outcomes c.m, ‖(W.run query [] (W.outcomeList f)).ket‖ ^ 2 =
      ∑ p, if (R p).answers.map (pad c.N) = W.outcomeList f then
        ((2 : ℝ) ^ c.S.tape)⁻¹ * ‖(R p).ket‖ ^ 2 else 0 := by
    intro f
    refine (EuclideanSpace.norm_sq_eq _).trans ?_
    have := norm_sq_sum_vec (k := c.S.n) (Mem := Mem c)
      (fun p => memOf c p.1 (recs c (toBits p.1) (R p).hist))
      (fun p => uni c • ((R p).ket : Qubits c.S.n → ℂ))
      (fun p => (R p).answers.map (pad c.N) = W.outcomeList f) (hinj f)
    simp only [sum_smul_sq] at this
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) this
    have e := (congrFun (inv f).2.1 y).trans (Finset.sum_apply _ _ _)
    exact congrArg (fun t : ℂ => ‖t‖ ^ 2) e
  -- exactly one outcome sequence of the new prover matches a run of the old one
  have huniq : ∀ p, ∃ f0 : W.Outcomes c.m, ∀ f : W.Outcomes c.m,
      (R p).answers.map (pad c.N) = W.outcomeList f ↔ f = f0 := by
    intro p
    have hl : ((R p).answers.map (pad c.N)).length = c.m := by
      rw [List.length_map]; exact (facts p).2.1
    have hmem : ∀ a ∈ (R p).answers.map (pad c.N), a.length = c.N := by
      have gen : ∀ cs : List Bits, ∀ a ∈ (c.S.run query (toBits p.1) cs).answers,
          a.length ≤ c.N := by
        intro cs
        induction cs using List.reverseRecOn with
        | nil => intro a ha; cases ha
        | append_singleton l d ih =>
          intro a ha
          rw [run_append] at ha
          simp only [Strategy.runStep] at ha
          rcases List.mem_append.1 ha with h | h
          · exact ih a h
          · rw [List.mem_singleton] at h
            rw [h]
            exact hG.lenA _ _
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact length_pad (gen _ b hb)
    let f0 : W.Outcomes c.m := fun i k =>
      (((R p).answers.map (pad c.N)).getD i []).getD k false
    have h0 : (R p).answers.map (pad c.N) = W.outcomeList f0 := by
      refine List.ext_getElem (by rw [hl, hlenf]) fun i h1 h2 => ?_
      have hi : i < c.m := by omega
      have hlen : (((R p).answers.map (pad c.N)).getD i []).length = W.outLen i := by
        rw [List.getD_eq_getElem _ _ h1, hmem _ (List.getElem_mem h1), houtLen ⟨i, hi⟩]
      unfold Strategy.outcomeList
      refine Eq.trans ?_ (List.getElem_ofFn _).symm
      rw [← List.getD_eq_getElem _ [] h1]
      exact (ofFn_getD _ _ hlen).symm
    refine ⟨f0, fun f => ⟨fun h => ?_, fun h => h ▸ h0⟩⟩
    have e : W.outcomeList f = W.outcomeList f0 := h.symm.trans h0
    unfold Strategy.outcomeList at e
    have := List.ofFn_inj.1 e
    funext i
    exact toBits_inj (congrFun this i)
  have htr : ∀ (f : W.Outcomes c.m) p, (R p).answers.map (pad c.N) = W.outcomeList f →
      (P (transcriptOf (W.run query [] (W.outcomeList f))) ↔ P (transcriptOf (R p))) := by
    intro f p h
    have e : transcriptOf (W.run query [] (W.outcomeList f)) =
        (transcriptOf (R p)).map (Prod.map id (pad c.N)) := by
      unfold transcriptOf
      rw [(inv f).1, ← (inv f).2.2 p h, ← h, List.zip_map_right]
    rw [e, hP]
  have lhs : ∀ f : W.Outcomes c.m,
      (if P (transcriptOf (W.run query [] (W.outcomeList f))) then
        ‖(W.run query [] (W.outcomeList f)).ket‖ ^ 2 else 0) =
      ∑ p, if (R p).answers.map (pad c.N) = W.outcomeList f then
        (if P (transcriptOf (R p)) then ((2 : ℝ) ^ c.S.tape)⁻¹ * ‖(R p).ket‖ ^ 2 else 0)
        else 0 := by
    intro f
    rw [hnorm f]
    split_ifs with h
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h' : (R p).answers.map (pad c.N) = W.outcomeList f
      · rw [if_pos h', if_pos h', if_pos ((htr f p h').1 h)]
      · rw [if_neg h', if_neg h']
    · refine (Finset.sum_eq_zero fun p _ => ?_).symm
      by_cases h' : (R p).answers.map (pad c.N) = W.outcomeList f
      · rw [if_pos h', if_neg (fun hp => h ((htr f p h').2 hp))]
      · rw [if_neg h']
  simp only [lhs]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun cs _ => ?_
  obtain ⟨f0, hf0⟩ := huniq (u, cs)
  simp only [hf0]
  rw [Finset.sum_ite_eq' Finset.univ f0, if_pos (Finset.mem_univ _)]
  simp only [hR, mul_ite, mul_zero]

lemma avgCoins_zero (g : Bits → ℝ) : avgCoins 0 g = g [] := by
  unfold avgCoins
  rw [Fintype.sum_unique]
  simp [toBits]

lemma eventProb_new (c : Ctx) (hG : c.Good) (V : Verifier) (lam : ℕ) (hm : V.rounds lam = c.m)
    (hq : ∀ r j as, j < c.m → (V.query lam r j as).length = c.qL j)
    (hc : ∀ r j as, V.query lam r j (as.map (pad c.N)) = V.query lam r j as)
    (E : Bits → List (Bits × Bits) → Prop)
    (hE : ∀ r τ, E r (τ.map (Prod.map id (pad c.N))) ↔ E r τ) :
    (newS c hG.valid).eventProb V lam E = c.S.eventProb V lam E := by
  unfold Strategy.eventProb
  rw [hm]
  congr 1
  funext r
  rw [show (newS c hG.valid).tape = 0 from rfl, avgCoins_zero]
  unfold Strategy.runAgainst
  rw [sum_final c hG (V.query lam r) (hq r) (hc r) (E r) (hE r)]
  unfold avgCoins
  rw [Finset.mul_sum]

/-! ## The controller netlists -/

lemma net1 (S : Strategy) (j n σ w : ℕ) (h : ComputedBySize (S.toCore j) n σ) :
    ∃ gs : List MIPRE.SAT.Gate, ∃ ps : List ℕ, gs.length ≤ w * (σ * (σ + 1) + 1) ∧
      (∀ p ∈ ps, p < gs.length) ∧
      ∀ x : Bits, x.length = n → ps.map (fun p => (vals (inp x) gs).getD p false) =
        List.ofFn (fun i : Fin w => (S.toCore j x).getD i false) := by
  obtain ⟨F, hF, hFs⟩ := net_of_computedBySize h
  have := Net.ofFn (fun (i : Fin w) y => (F y).getD (2 * i.val + 1) false) (σ * (σ + 1) + 1)
    (fun i => Net.get hF _)
  obtain ⟨gs, ps, h1, h2, h3⟩ := this
  refine ⟨gs, ps, h1, h2, fun x hx => ?_⟩
  rw [← h3 (inp x)]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [(hFs x hx).2, getD_packOne_odd]

lemma net2 (S : Strategy) (j n σ N : ℕ) (h : ComputedBySize (S.toVerifier j) n σ)
    (hN : ∀ v, (S.toVerifier j v).length ≤ N) :
    ∃ gs : List MIPRE.SAT.Gate, ∃ ps : List ℕ, gs.length ≤ N * (2 * (σ * (σ + 1)) + 9) ∧
      (∀ p ∈ ps, p < gs.length) ∧
      ∀ x : Bits, x.length = n → ps.map (fun p => (vals (inp x) gs).getD p false) =
        pad N (S.toVerifier j x) := by
  obtain ⟨F, hF, hFs⟩ := net_of_computedBySize h
  have := Net.ofFn (fun (i : Fin N) y => (F y).getD (2 * i.val + 1) false
      || !((F y).getD (2 * i.val) false)) (2 * (σ * (σ + 1)) + 9)
    (fun i => (Net.or (Net.get hF (2 * i.val + 1)) (Net.not (Net.get hF (2 * i.val)))).mono
      (by omega))
  obtain ⟨gs, ps, h1, h2, h3⟩ := this
  refine ⟨gs, ps, h1, h2, fun x hx => ?_⟩
  rw [← h3 (inp x), ← ofFn_pad (hN x)]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [(hFs x hx).2, (hFs x hx).2]

/-! ## Sizes -/

lemma size_new (c : Ctx) (hG : c.Good) (B Q G : ℕ) (hB : c.S.size ≤ B)
    (hQ : ∀ j, j < c.m → c.qL j ≤ Q) (h1 : ∀ j, (c.gs1 j).length ≤ G)
    (h2 : ∀ j, (c.gs2 j).length ≤ G) :
    (newS c hG.valid).size ≤ B + B + 2 + c.m * (Q + B + c.N + G + G) + c.m
      + c.m * (Q + (9 * G + B + B + B + 9 * G + c.N) + c.N) := by
  have hn : c.S.n ≤ B := le_trans (by unfold Strategy.size; omega) hB
  have ht : c.S.tape ≤ B := le_trans (by unfold Strategy.size; omega) hB
  have hstep : ∀ j, (c.S.stepAt j).inW.length ≤ B ∧ (c.S.stepAt j).circ.length ≤ B ∧
      (c.S.stepAt j).outW.length ≤ B := by
    intro j
    unfold Strategy.stepAt
    rw [List.getD_eq_getElem?_getD]
    cases h : c.S.steps[j]? with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | some s =>
      have hs : s ∈ c.S.steps := List.mem_of_getElem? h
      have := List.single_le_sum
        (l := c.S.steps.map fun s => s.inW.length + s.circ.size + s.outW.length)
        (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hs)
      have h3 : s.inW.length + s.circ.length + s.outW.length ≤ B :=
        this.trans (le_trans (by unfold Strategy.size; omega) hB)
      simp only [Option.getD_some]
      omega
  have hmem : Fintype.card (Mem c) ≤ B + 2 + c.m * (Q + B + c.N + G + G) := by
    have e : Fintype.card (Mem c) = c.S.tape + (2 + ∑ j : Fin c.m,
        (c.qL j + (c.S.outLen j + (c.N + ((c.gs1 j).length + (c.gs2 j).length))))) := by
      simp only [Mem, Kind, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
        Fintype.card_bool]
    have hs : ∑ j : Fin c.m,
        (c.qL j + (c.S.outLen j + (c.N + ((c.gs1 j).length + (c.gs2 j).length))))
        ≤ ∑ _j : Fin c.m, (Q + B + c.N + G + G) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have a := hQ j j.2
      have b : c.S.outLen j ≤ B := (hstep j).2.2
      have d := h1 j
      have e := h2 j
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    omega
  have hsteps : ((newS c hG.valid).steps.map
        fun s => s.inW.length + s.circ.size + s.outW.length).sum
      ≤ c.m * (Q + (9 * G + B + B + B + 9 * G + c.N) + c.N) := by
    refine le_trans (List.sum_le_card_nsmul _ (Q + (9 * G + B + B + B + 9 * G + c.N) + c.N)
      (fun x hx => ?_)) (by simp [newS])
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hs
    have a : (lQ c j).length ≤ Q := by simpa [lQ] using hQ j j.2
    have b : (lA c j).length = c.N := by simp [lA]
    have d := length_round c hG.valid j
    have e1 := hstep j
    have e2 : c.S.outLen j ≤ B := e1.2.2
    have f := h1 j
    have g := h2 j
    show (lQ c j).length + (roundCirc c hG.valid j).length + (lA c j).length ≤ _
    omega
  have hlen : (newS c hG.valid).steps.length = c.m := by simp [newS]
  have htape : (newS c hG.valid).tape = 0 := rfl
  have hnn : (newS c hG.valid).n = c.S.n + Fintype.card (Mem c) := rfl
  have hsize : (newS c hG.valid).size = (newS c hG.valid).n + (newS c hG.valid).tape +
      (newS c hG.valid).steps.length +
      ((newS c hG.valid).steps.map fun s => s.inW.length + s.circ.size + s.outW.length).sum := rfl
  omega

lemma valid_new (c : Ctx) (hG : c.Good) : (newS c hG.valid).Valid := by
  refine ⟨norm_initVec c hG.valid.1, fun s hs => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hs
  exact ⟨nodup_lQ c j, nodup_lA c j⟩

lemma normal_new (c : Ctx) (hG : c.Good) : (newS c hG.valid).IsNormalForm c.m := by
  refine ⟨rfl, by simp [newS], fun _ _ => rfl, fun _ _ => rfl, fun j j' hj hj' hne a ha => ?_⟩
  rw [stepAt_newS c hG.valid j' hj'] at ha
  rw [stepAt_newS c hG.valid j hj]
  set J : Fin c.m := ⟨j, hj⟩ with hJ
  set J' : Fin c.m := ⟨j', hj'⟩ with hJ'
  have hJne : J' ≠ J := fun h => hne (congrArg Fin.val h).symm
  have ha' : a ∈ lA c J' := ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha'
  refine ⟨fun h => ?_, fun h => ?_, fun g hg k => ?_⟩
  · have h' : wA c J' i ∈ lA c J := h
    obtain ⟨i', hi'⟩ := List.mem_ofFn.1 h'
    have := wR_inj c _ _ _ _ hi'
    exact hJne (Sigma.mk.inj_iff.1 this).1.symm
  · have h' : wA c J' i ∈ lQ c J := h
    obtain ⟨i', hi'⟩ := List.mem_ofFn.1 h'
    have := wR_inj c _ _ _ _ hi'
    exact hJne (Sigma.mk.inj_iff.1 this).1.symm
  · exact within_round c hG.valid J g hg k J' hJne i

/-! ## The query lengths of the repeated encrypted verifier -/

lemma hat_query_length (E : EncScheme) (hE : E.IsEfficient) (V : Verifier) (hV : V.IsEfficient)
    (lam : ℕ) (r : Bits) (j : ℕ) (as : List Bits) :
    ((hatV E V).query lam r j as).length = (hatV E V).qLen lam j := by
  obtain ⟨_, _, _, _, hgen, henc, _⟩ := hE
  have hqv := hV.2.2.2.1
  show (hatMessage E V lam j _ _ _).length =
    (pack [zeros (E.pkLen lam), zeros (E.ctLen lam (V.qLen lam j)),
      zeros (if j = 0 then 0 else E.ctLen lam (E.skLen lam))]).length
  unfold hatMessage
  apply length_pack_congr
  simp only [List.map_cons, List.map_nil, (hgen _ _).1, henc, hqv, zeros,
    List.length_replicate]
  split_ifs with h
  · simp
  · simp only [henc, hatKeys, (hgen _ _).2]

lemma par_query_length (E : EncScheme) (hE : E.IsEfficient) (V : Verifier) (hV : V.IsEfficient)
    (k t lam : ℕ) (r : Bits) (j : ℕ) (as : List Bits) :
    ((hatPar E V k t).query lam r j as).length =
      (pack (List.replicate k (zeros ((hatV E V).qLen lam j)))).length := by
  show (pack (List.ofFn fun i : Fin k => (hatV E V).query lam
    (coordCoins ((hatV E V).coins lam) i r) j (coordAnswers i as))).length = _
  apply length_pack_congr
  rw [List.map_ofFn, List.map_replicate]
  have : (List.length ∘ fun i : Fin k => (hatV E V).query lam
      (coordCoins ((hatV E V).coins lam) i r) j (coordAnswers i as)) =
      fun _ => (hatV E V).qLen lam j := by
    funext i
    exact hat_query_length E hE V hV _ _ _ _
  rw [this, List.ofFn_const]
  simp [zeros]

lemma coordAnswers_pad (i N : ℕ) (as : List Bits) :
    coordAnswers i (as.map (pad N)) = coordAnswers i as := by
  unfold coordAnswers
  rw [List.map_map]
  exact List.map_congr_left fun a _ => coordMsg_pad i N a

lemma coordTranscript_pad (i N : ℕ) (τ : List (Bits × Bits)) :
    coordTranscript i (τ.map (Prod.map id (pad N))) = coordTranscript i τ := by
  unfold coordTranscript
  rw [List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp [coordMsg_pad]

lemma acceptCount_pad (W : Verifier) (lam : ℕ) (I : List ℕ) (r : Bits) (N : ℕ)
    (τ : List (Bits × Bits)) :
    W.acceptCount lam I r (τ.map (Prod.map id (pad N))) = W.acceptCount lam I r τ := by
  unfold Verifier.acceptCount Verifier.coordVerdict
  simp only [coordTranscript_pad]

lemma par_query_pad (E : EncScheme) (V : Verifier) (k t lam N : ℕ) (r : Bits) (j : ℕ)
    (as : List Bits) :
    (hatPar E V k t).query lam r j (as.map (pad N)) = (hatPar E V k t).query lam r j as := by
  show pack (List.ofFn fun i : Fin k => (hatV E V).query lam
      (coordCoins ((hatV E V).coins lam) i r) j (coordAnswers i (as.map (pad N)))) =
    pack (List.ofFn fun i : Fin k => (hatV E V).query lam
      (coordCoins ((hatV E V).coins lam) i r) j (coordAnswers i as))
  simp only [coordAnswers_pad]

/-! ## The theorem -/

lemma poly_of_polyBound {f : ℕ → ℕ} (h : PolyBound f) :
    ∃ P : Polynomial ℕ, ∀ n, f n ≤ P.eval n := h

lemma len_view_le (items : List Bits) (K b : ℕ) (hl : items.length ≤ K)
    (hb : ∀ x ∈ items, x.length ≤ b) : (pack items).length ≤ K * (2 * b + 1) := by
  rw [length_pack]
  refine le_trans (List.sum_le_card_nsmul _ (2 * b + 1) (fun x hx => ?_)) ?_
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := hb y hy
    omega
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hl

lemma length_flattenPairs (l : List (Bits × Bits)) : (flattenPairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : flattenPairs (a :: l) = [a.1, a.2] ++ flattenPairs l := by simp [flattenPairs]
    rw [e, List.length_append, ih]
    simp; omega

lemma len_le (S : Strategy) (qL : ℕ → ℕ) (m Q B : ℕ) (hQ : ∀ j, j < m → qL j ≤ Q)
    (ht : S.tape ≤ B) (ho : ∀ j, S.outLen j ≤ B) (j : ℕ) (hj : j < m) :
    len1 S qL j ≤ (2 * m + 2) * (2 * (Q + B) + 1) ∧
      len2 S qL j ≤ (2 * m + 2) * (2 * (Q + B) + 1) := by
  have hp : ∀ n ≤ m, ∀ x ∈ flattenPairs ((List.range n).map fun i =>
      (zeros (qL i), zeros (S.outLen i))), x.length ≤ Q + B := by
    intro n hn x hx
    unfold flattenPairs at hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    have hi' : i < m := lt_of_lt_of_le (List.mem_range.1 hi) hn
    have a := hQ i hi'
    have b := ho i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [zeros] <;> omega
  constructor
  · refine len_view_le _ _ _ ?_ (fun x hx => ?_)
    · simp [length_flattenPairs]; omega
    · rcases List.mem_append.1 hx with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · simp [zeros]; omega
        · exact hp j hj.le x h
      · rw [List.mem_singleton] at h
        subst h
        have := hQ j hj
        simp [zeros]; omega
  · refine len_view_le _ _ _ ?_ (fun x hx => ?_)
    · simp [length_flattenPairs]; omega
    · rcases List.mem_cons.1 hx with rfl | h
      · simp [zeros]; omega
      · exact hp (j + 1) hj x h

theorem normal_form (E : EncScheme) (hE : E.IsEfficient) (V : Verifier) (hV : V.IsEfficient)
    (B : ℕ → Strategy) (hB : IsQPT B) (k' : ℕ → ℕ) (hk' : PolyBound k') :
    ∃ B' : ℕ → Strategy,
      (∀ lam, (B' lam).Valid) ∧ PolyBound (fun lam => (B' lam).size) ∧
      (∀ lam, (B' lam).IsNormalForm (V.rounds lam)) ∧
      ∀ lam t',
        (B' lam).acceptProb (hatPar E V (k' lam) t') lam
          = (B lam).acceptProb (hatPar E V (k' lam) t') lam ∧
        ∀ (rstar : Bits) (s : ℤ),
          tailGiven E V (B' lam) lam (k' lam) t' rstar s
            = tailGiven E V (B lam) lam (k' lam) t' rstar s := by
  obtain ⟨hvalid, hsize, hcore, hver, L, hL, hbound⟩ := hB
  obtain ⟨s1, hs1, hc1⟩ := hcore
  obtain ⟨s2, hs2, hc2⟩ := hver
  obtain ⟨Ps1, hPs1⟩ := poly_of_polyBound hs1
  obtain ⟨Ps2, hPs2⟩ := poly_of_polyBound hs2
  obtain ⟨PB, hPB⟩ := poly_of_polyBound hsize
  obtain ⟨PL, hPL⟩ := poly_of_polyBound hL
  obtain ⟨Pk, hPk⟩ := poly_of_polyBound hk'
  obtain ⟨Pm, hPm⟩ := poly_of_polyBound hV.1
  obtain ⟨sq, hsq, hqb⟩ := hV.2.2.1
  obtain ⟨Pq, hPq⟩ := poly_of_polyBound hsq
  obtain ⟨sc, hsc, hct⟩ := hE.2.2.2.1
  obtain ⟨Pc, hPc⟩ := poly_of_polyBound hsc
  obtain ⟨Ppk, hPpk⟩ := poly_of_polyBound hE.1
  obtain ⟨Psk, hPsk⟩ := poly_of_polyBound hE.2.1
  -- polynomial bounds
  let X : Polynomial ℕ := Polynomial.X
  let PH : Polynomial ℕ := 2 * (Ppk + Pc.comp (X + Pq) + Pc.comp (X + Psk)) + 3
  let PQ : Polynomial ℕ := Pk * (2 * PH + 1)
  let PV : Polynomial ℕ := (2 * Pm + 2) * (2 * (PQ + PB) + 1)
  let Pσ : Polynomial ℕ := Ps1.comp (X + Pm + PV) + Ps2.comp (X + Pm + PV)
  let PG : Polynomial ℕ := PB * (Pσ * (Pσ + 1) + 1) + PL * (2 * (Pσ * (Pσ + 1)) + 9)
  let Ptot : Polynomial ℕ := PB + PB + 2 + Pm * (PQ + PB + PL + PG + PG) + Pm
      + Pm * (PQ + (9 * PG + PB + PB + PB + 9 * PG + PL) + PL)
  -- per security parameter
  have main : ∀ lam, ∃ W : Strategy, W.Valid ∧ W.size ≤ Ptot.eval lam ∧
      W.IsNormalForm (V.rounds lam) ∧
      ∀ t', W.acceptProb (hatPar E V (k' lam) t') lam
            = (B lam).acceptProb (hatPar E V (k' lam) t') lam ∧
        ∀ (rstar : Bits) (s : ℤ),
          tailGiven E V W lam (k' lam) t' rstar s
            = tailGiven E V (B lam) lam (k' lam) t' rstar s := by
    intro lam
    set S := B lam with hS
    set m := V.rounds lam with hm
    set qL : ℕ → ℕ := fun j =>
      (pack (List.replicate (k' lam) (zeros ((hatV E V).qLen lam j)))).length with hqL
    set N := L lam with hN
    have hSsize : S.size ≤ PB.eval lam := hPB lam
    have hNle : N ≤ PL.eval lam := hPL lam
    have hmle : m ≤ Pm.eval lam := hPm lam
    have hQ : ∀ j, j < m → qL j ≤ PQ.eval lam := by
      intro j hj
      have hqv : V.qLen lam j ≤ Pq.eval lam := (hqb lam j hj).trans (hPq lam)
      have hct1 : E.ctLen lam (V.qLen lam j) ≤ (Pc.comp (X + Pq)).eval lam := by
        refine (hct lam _).2.trans ((hPc _).trans ?_)
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact eval_mono Pc (by omega)
      have hct2 : E.ctLen lam (E.skLen lam) ≤ (Pc.comp (X + Psk)).eval lam := by
        refine (hct lam _).2.trans ((hPc _).trans ?_)
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact eval_mono Pc (by have := hPsk lam; omega)
      have hH : (hatV E V).qLen lam j ≤ PH.eval lam := by
        show (pack [zeros (E.pkLen lam), zeros (E.ctLen lam (V.qLen lam j)),
          zeros (if j = 0 then 0 else E.ctLen lam (E.skLen lam))]).length ≤ _
        have h3 : (if j = 0 then 0 else E.ctLen lam (E.skLen lam))
            ≤ E.ctLen lam (E.skLen lam) := by split_ifs <;> omega
        have h4 := hPpk lam
        rw [length_pack]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zeros,
          List.length_replicate, PH, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat]
        omega
      show (pack (List.replicate (k' lam) (zeros ((hatV E V).qLen lam j)))).length ≤ _
      refine le_trans (len_view_le _ (k' lam) (PH.eval lam) (by simp) (fun x hx => ?_)) ?_
      · rw [(List.mem_replicate.1 hx).2]
        simpa [zeros] using hH
      · simp only [PQ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
          Polynomial.eval_one]
        exact Nat.mul_le_mul_right _ (hPk lam)
    have hstep : ∀ j, (S.stepAt j).inW.length ≤ PB.eval lam ∧ S.outLen j ≤ PB.eval lam := by
      intro j
      unfold Strategy.outLen Strategy.stepAt
      rw [List.getD_eq_getElem?_getD]
      cases h : S.steps[j]? with
      | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      | some s =>
        have hs : s ∈ S.steps := List.mem_of_getElem? h
        have := List.single_le_sum
          (l := S.steps.map fun s => s.inW.length + s.circ.size + s.outW.length)
          (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hs)
        have h3 : s.inW.length + s.circ.size + s.outW.length ≤ PB.eval lam :=
          this.trans (le_trans (by unfold Strategy.size; omega) hSsize)
        simp only [Option.getD_some]
        omega
    have htape : S.tape ≤ PB.eval lam := le_trans (by unfold Strategy.size; omega) hSsize
    have hview : ∀ j, j < m → len1 S qL j ≤ PV.eval lam ∧ len2 S qL j ≤ PV.eval lam := by
      intro j hj
      have := len_le S qL m (PQ.eval lam) (PB.eval lam) hQ htape (fun j => (hstep j).2) j hj
      have e : (2 * m + 2) * (2 * (PQ.eval lam + PB.eval lam) + 1) ≤ PV.eval lam := by
        simp only [PV, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
          Polynomial.eval_one]
        exact Nat.mul_le_mul_right _ (by omega)
      exact ⟨this.1.trans e, this.2.trans e⟩
    have hσ : ∀ j n, j < m → n ≤ PV.eval lam →
        s1 (lam + j + n) ≤ Pσ.eval lam ∧ s2 (lam + j + n) ≤ Pσ.eval lam := by
      intro j n hj hn
      have a : lam + j + n ≤ (X + Pm + PV).eval lam := by
        simp only [X, Polynomial.eval_add, Polynomial.eval_X]
        omega
      have b1 : s1 (lam + j + n) ≤ (Ps1.comp (X + Pm + PV)).eval lam := by
        rw [Polynomial.eval_comp]
        exact (hPs1 _).trans (eval_mono _ a)
      have b2 : s2 (lam + j + n) ≤ (Ps2.comp (X + Pm + PV)).eval lam := by
        rw [Polynomial.eval_comp]
        exact (hPs2 _).trans (eval_mono _ a)
      simp only [Pσ, Polynomial.eval_add]
      omega
    have n1 : ∀ j : Fin m, ∃ gs : List MIPRE.SAT.Gate, ∃ ps : List ℕ,
        gs.length ≤ PG.eval lam ∧ (∀ p ∈ ps, p < gs.length) ∧
        ∀ x : Bits, x.length = len1 S qL j → ps.map (fun p => (vals (inp x) gs).getD p false) =
          List.ofFn (fun i : Fin (S.stepAt j).inW.length => (S.toCore j x).getD i false) := by
      intro j
      obtain ⟨gs, ps, h1, h2, h3⟩ := net1 S j _ _ (S.stepAt j).inW.length
        (hc1 lam j (len1 S qL j))
      refine ⟨gs, ps, h1.trans ?_, h2, h3⟩
      have a := (hσ j _ j.2 (hview j j.2).1).1
      have b := (hstep j).1
      refine le_trans (Nat.mul_le_mul b (Nat.add_le_add_right
        (Nat.mul_le_mul a (Nat.add_le_add_right a 1)) 1)) ?_
      simp only [PG, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      exact Nat.le_add_right _ _
    have n2 : ∀ j : Fin m, ∃ gs : List MIPRE.SAT.Gate, ∃ ps : List ℕ,
        gs.length ≤ PG.eval lam ∧ (∀ p ∈ ps, p < gs.length) ∧
        ∀ x : Bits, x.length = len2 S qL j → ps.map (fun p => (vals (inp x) gs).getD p false) =
          pad N (S.toVerifier j x) := by
      intro j
      obtain ⟨gs, ps, h1, h2, h3⟩ := net2 S j _ _ N (hc2 lam j (len2 S qL j))
        (fun v => (hbound lam j v).2)
      refine ⟨gs, ps, h1.trans ?_, h2, h3⟩
      have a := (hσ j _ j.2 (hview j j.2).2).2
      refine le_trans (Nat.mul_le_mul hNle (Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul a (Nat.add_le_add_right a 1))) 9)) ?_
      simp only [PG, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      exact Nat.le_add_left _ _
    choose gs1 ps1 g1 g2 g3 using n1
    choose gs2 ps2 k1 k2 k3 using n2
    let c : Ctx := ⟨S, m, qL, N, gs1, ps1, gs2, ps2⟩
    have hG : c.Good :=
      ⟨hvalid lam, fun j v => (hbound lam j v).2, g2, k2, g3, k3⟩
    refine ⟨newS c hG.valid, valid_new c hG, ?_, normal_new c hG, fun t' => ?_⟩
    · refine (size_new c hG (PB.eval lam) (PQ.eval lam) (PG.eval lam) hSsize hQ g1 k1).trans ?_
      show PB.eval lam + PB.eval lam + 2
            + m * (PQ.eval lam + PB.eval lam + N + PG.eval lam + PG.eval lam) + m
            + m * (PQ.eval lam + (9 * PG.eval lam + PB.eval lam + PB.eval lam + PB.eval lam
              + 9 * PG.eval lam + N) + N) ≤ _
      simp only [Ptot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
      gcongr
    have ev : ∀ P : Bits → List (Bits × Bits) → Prop,
        (∀ r τ, P r (τ.map (Prod.map id (pad N))) ↔ P r τ) →
        (newS c hG.valid).eventProb (hatPar E V (k' lam) t') lam P
          = S.eventProb (hatPar E V (k' lam) t') lam P := by
      intro P hP
      exact eventProb_new c hG (hatPar E V (k' lam) t') lam rfl
        (fun r j as _ => par_query_length E hE V hV _ _ _ _ _ _)
        (fun r j as => par_query_pad E V _ _ _ _ _ _ _) P hP
    constructor
    · refine ev _ (fun r τ => ?_)
      have : (hatPar E V (k' lam) t').verdict lam r (τ.map (Prod.map id (pad N)))
          = (hatPar E V (k' lam) t').verdict lam r τ := by
        show decide (t' ≤ (hatV E V).acceptCount lam (List.range (k' lam)) r
            (τ.map (Prod.map id (pad N))))
          = decide (t' ≤ (hatV E V).acceptCount lam (List.range (k' lam)) r τ)
        rw [acceptCount_pad]
      rw [this]
    · intro rstar s
      unfold tailGiven
      congr 1
      refine ev _ (fun r τ => ?_)
      rw [acceptCount_pad]
  choose B' h1 h2 h3 h4 using main
  exact ⟨B', h1, ⟨Ptot, h2⟩, h3, h4⟩

end TightPQRepetition.Main.Dev.T51N

namespace TightPQRepetition.Main

open QAlgorithms

theorem chk_normal_form_prover (E : EncScheme) (hE : E.IsEfficient) (V : Verifier)
    (hV : V.IsEfficient)
    (B : ℕ → Strategy) (hB : IsQPT B) (k' : ℕ → ℕ) (hk' : PolyBound k') :
    ∃ B' : ℕ → Strategy,
      (∀ lam, (B' lam).Valid) ∧ PolyBound (fun lam => (B' lam).size) ∧
      (∀ lam, (B' lam).IsNormalForm (V.rounds lam)) ∧
      ∀ lam t',
        (B' lam).acceptProb (hatPar E V (k' lam) t') lam
          = (B lam).acceptProb (hatPar E V (k' lam) t') lam ∧
        ∀ (rstar : Bits) (s : ℤ),
          tailGiven E V (B' lam) lam (k' lam) t' rstar s
            = tailGiven E V (B lam) lam (k' lam) t' rstar s :=
  Dev.T51N.normal_form E hE V hV B hB k' hk'

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_normal_form_prover := @TightPQRepetition.Main.chk_normal_form_prover
