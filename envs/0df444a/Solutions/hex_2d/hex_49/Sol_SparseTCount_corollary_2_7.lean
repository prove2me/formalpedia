-- Prove2me | solution 1 for SparseTCount.corollary_2_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:09:36.292437+00:00
-- url     : https://prove2.me/submissions/9da208da-e383-4db7-9533-fbcec4f59f88
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM
import Definitions.hex_77.hex_8f.Def_ConstOverheadCompile_Main_Gadgets
import Theorems.hex_1e.hex_8d.Thm_SparseTCount_theorem_3_2
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace A8C27

open SparseTCount QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

/-- The permutation matrix of a map on basis states. -/
def PM {q : ℕ} (f : Qubits q → Qubits q) : Matrix (Qubits q) (Qubits q) ℂ :=
  fun y z => if y = f z then 1 else 0

lemma PM_mul {q : ℕ} (f g : Qubits q → Qubits q) : PM f * PM g = PM (f ∘ g) := by
  ext y z
  simp only [PM, Matrix.mul_apply, Function.comp_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (g z)]
  · simp
  · intro b _ hb; rw [if_neg hb]
  · simp

lemma PM_id {q : ℕ} : PM (id : Qubits q → Qubits q) = 1 := by
  ext y z
  simp [PM, Matrix.one_apply]

/-- Merge: the bits of `u` on the range of `w`, those of `y` elsewhere. -/
noncomputable def merge {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N) (u : Qubits k) : Qubits N :=
  by classical exact fun a => if h : ∃ i, w i = a then u (Classical.choose h) else y a

lemma merge_comp {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N) (u : Qubits k) :
    merge w y u ∘ w = u := by
  funext i
  simp only [Function.comp_apply, merge]
  have h : ∃ i', w i' = w i := ⟨i, rfl⟩
  rw [dif_pos h]
  congr 1
  exact w.injective (Classical.choose_spec h)

lemma merge_off {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N) (u : Qubits k) (a : Fin N)
    (ha : a ∉ Set.range w) : merge w y u a = y a := by
  simp only [merge]
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact ha ⟨i, hi⟩

lemma merge_self {k N : ℕ} (w : Fin k ↪ Fin N) (y v : Qubits N)
    (hv : ∀ a, a ∉ Set.range w → v a = y a) : merge w y (v ∘ w) = v := by
  funext a
  simp only [merge]
  split_ifs with h
  · simp only [Function.comp_apply]
    rw [Classical.choose_spec h]
  · exact (hv a (fun ⟨i, hi⟩ => h ⟨i, hi⟩)).symm

lemma embedOp_mul {k N : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N) :
    embedOp A w * embedOp B w = embedOp (A * B) w := by
  classical
  ext y z
  simp only [Matrix.mul_apply, embedOp, Matrix.of_apply]
  by_cases hyz : ∀ a : Fin N, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    -- restrict to v agreeing with y off the range
    have hterm : ∀ v : Qubits N, (if ∀ a : Fin N, a ∉ Set.range w → y a = v a then A (y ∘ w) (v ∘ w) else 0) *
        (if ∀ a : Fin N, a ∉ Set.range w → v a = z a then B (v ∘ w) (z ∘ w) else 0) =
        if (∀ a : Fin N, a ∉ Set.range w → v a = y a) then A (y ∘ w) (v ∘ w) * B (v ∘ w) (z ∘ w) else 0 := by
      intro v
      by_cases hv : ∀ a : Fin N, a ∉ Set.range w → v a = y a
      · rw [if_pos hv, if_pos (fun a ha => (hv a ha).symm),
          if_pos (fun a ha => (hv a ha).trans (hyz a ha))]
      · rw [if_neg hv]
        by_cases h1 : ∀ a : Fin N, a ∉ Set.range w → y a = v a
        · exact absurd (fun a ha => (h1 a ha).symm) hv
        · rw [if_neg h1, zero_mul]
    simp only [hterm]
    rw [← Finset.sum_filter]
    apply Finset.sum_nbij' (fun v => v ∘ w) (fun u => merge w y u)
    · intro v _; exact Finset.mem_univ _
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha
      exact merge_off w y u a ha
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact merge_self w y v hv
    · intro u _
      exact merge_comp w y u
    · intro v _
      rfl
  · rw [if_neg hyz]
    apply Finset.sum_eq_zero
    intro v _
    by_cases h1 : ∀ a : Fin N, a ∉ Set.range w → y a = v a
    · by_cases h2 : ∀ a : Fin N, a ∉ Set.range w → v a = z a
      · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hyz
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The bit-flip matrix. -/
def Xb : Matrix Bool Bool ℂ := fun a b => if a = b then 0 else 1

lemma HSSH : hadamard * rot (Real.pi / 2) * rot (Real.pi / 2) * hadamard = Xb := by
  have hI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [show (((Real.pi / 2 : ℝ) : ℂ)) = (Real.pi : ℂ) / 2 by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, hadamard, rot, Xb, Fintype.sum_bool, Matrix.diagonal_apply, hI] <;>
    simp only [← sq, hs, Complex.I_sq] <;> ring_nf <;> simp only [hs] <;> norm_num

/-- A one-qubit matrix as a matrix on `Qubits 1`. -/
def M1 (A : Matrix Bool Bool ℂ) : Matrix (Qubits 1) (Qubits 1) ℂ := fun u v => A (u 0) (v 0)

/-- `Qubits 1 ≃ Bool`. -/
def e1 : Qubits 1 ≃ Bool where
  toFun w := w 0
  invFun b := fun _ => b
  left_inv w := by funext i; fin_cases i; rfl
  right_inv b := rfl

lemma M1_mul (A B : Matrix Bool Bool ℂ) : M1 A * M1 B = M1 (A * B) := by
  ext u v
  simp only [M1, Matrix.mul_apply]
  exact Fintype.sum_equiv e1 _ _ (fun w => rfl)

/-- Flip one wire. -/
def flipAt {N : ℕ} (q : Fin N) (z : Qubits N) : Qubits N := Function.update z q (!z q)

/-- The one-wire embedding. -/
def wire1 {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

lemma range_wire1 {N : ℕ} (q : Fin N) (a : Fin N) : a ∈ Set.range (wire1 q) ↔ a = q := by
  constructor
  · rintro ⟨i, hi⟩; exact hi.symm
  · intro h; exact ⟨0, h.symm⟩

lemma embedOp_X {N : ℕ} (q : Fin N) : embedOp (M1 Xb) (wire1 q) = PM (flipAt q) := by
  classical
  ext y z
  simp only [embedOp, Matrix.of_apply, PM, M1, Xb, Function.comp_apply]
  have hw0 : (wire1 q) 0 = q := rfl
  simp only [hw0]
  have hfq : flipAt q z q = !z q := by simp [flipAt]
  have hfa : ∀ a, a ≠ q → flipAt q z a = z a := fun a ha => by simp [flipAt, ha]
  by_cases hoff : ∀ a : Fin N, a ∉ Set.range (wire1 q) → y a = z a
  · rw [if_pos hoff]
    by_cases hq : y q = z q
    · rw [if_pos hq]
      refine (if_neg ?_).symm
      intro h
      have := congrFun h q
      rw [hfq] at this
      rw [this] at hq
      cases hz : z q <;> simp [hz] at hq
    · rw [if_neg hq]
      refine (if_pos ?_).symm
      funext a
      by_cases ha : a = q
      · subst ha
        rw [hfq]
        cases hz : z a <;> cases hy : y a <;> simp_all
      · rw [hfa a ha]
        exact hoff a (fun h => ha ((range_wire1 q a).mp h))
  · rw [if_neg hoff]
    refine (if_neg ?_).symm
    intro h
    apply hoff
    intro a ha
    rw [h, hfa a (fun h' => ha ((range_wire1 q a).mpr h'))]

/-- The X gate as a Clifford circuit `H S S H` on wire `q`. -/
noncomputable def Xc {N : ℕ} (q : Fin N) : UCircuit N :=
  [app1 hadamard (Or.inl (by simp [CliffordT])) q,
   app1 (rot (Real.pi / 2)) (Or.inr rfl) q,
   app1 (rot (Real.pi / 2)) (Or.inr rfl) q,
   app1 hadamard (Or.inl (by simp [CliffordT])) q]

lemma Xc_unitary {N : ℕ} (q : Fin N) : Circuit.unitary (Xc q) = PM (flipAt q) := by
  show embedOp (M1 hadamard) (wire1 q) * (embedOp (M1 (rot (Real.pi / 2))) (wire1 q) *
    (embedOp (M1 (rot (Real.pi / 2))) (wire1 q) * (embedOp (M1 hadamard) (wire1 q) * 1))) = _
  rw [mul_one, embedOp_mul, embedOp_mul, embedOp_mul, M1_mul, M1_mul, M1_mul, ← mul_assoc,
    ← mul_assoc, HSSH, embedOp_X]

/-! ### Flip maps and layers -/

/-- XOR a pattern onto the bits. -/
def flipSet {N : ℕ} (P : Fin N → Bool) (z : Qubits N) : Qubits N := fun j => xor (z j) (P j)

lemma flipAt_eq {N : ℕ} (q : Fin N) : flipAt q = flipSet (fun j => decide (j = q)) := by
  funext z j
  simp only [flipAt, flipSet]
  by_cases h : j = q
  · subst h; simp
  · simp [h]

lemma flipSet_comp {N : ℕ} (P Q : Fin N → Bool) :
    flipSet P ∘ flipSet Q = flipSet (fun j => xor (Q j) (P j)) := by
  funext z j
  simp only [flipSet, Function.comp_apply, Bool.xor_assoc]

lemma flipSet_false {N : ℕ} : flipSet (fun _ : Fin N => false) = id := by
  funext z j
  simp [flipSet]

lemma unitary_nil {N : ℕ} : Circuit.unitary ([] : UCircuit N) = 1 := rfl

lemma unitary_append {N : ℕ} (c₁ c₂ : UCircuit N) :
    Circuit.unitary (c₁ ++ c₂) = Circuit.unitary c₂ * Circuit.unitary c₁ := by
  simp only [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

/-- X gates on every wire of a list. -/
noncomputable def layerX {N : ℕ} (L : List (Fin N)) : UCircuit N := L.flatMap Xc

lemma layerX_unitary {N : ℕ} (L : List (Fin N)) (hL : L.Nodup) :
    Circuit.unitary (layerX L) = PM (flipSet (fun j => decide (j ∈ L))) := by
  induction L with
  | nil =>
    simp only [layerX, List.flatMap_nil, unitary_nil, List.not_mem_nil, decide_false,
      flipSet_false, PM_id]
  | cons q L ih =>
    rw [List.nodup_cons] at hL
    have e : layerX (q :: L) = Xc q ++ layerX L := by simp [layerX, List.flatMap_cons]
    rw [e, unitary_append, ih hL.2, Xc_unitary, flipAt_eq, PM_mul, flipSet_comp]
    congr 2
    funext j
    by_cases hj : j = q
    · subst hj; simp [hL.1]
    · simp [hj]

lemma ofMatrix1_ne_tGate_of (A : Matrix Bool Bool ℂ) (a b : Bool) (h : A a b ≠ gateT a b) :
    Gate.ofMatrix1 A ≠ tGate := by
  intro hA
  simp only [tGate, Gate.ofMatrix1, Gate.mk.injEq, heq_eq_eq, true_and] at hA
  apply h
  have := congrFun (congrFun hA (fun _ => a)) (fun _ => b)
  simpa using this

lemma hadamard_ne_t : Gate.ofMatrix1 hadamard ≠ tGate := by
  apply ofMatrix1_ne_tGate_of hadamard false true
  simp [hadamard, gateT]

lemma rot_ne_t : Gate.ofMatrix1 (rot (Real.pi / 2)) ≠ tGate := by
  apply ofMatrix1_ne_tGate_of _ true true
  have hI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [show (((Real.pi / 2 : ℝ) : ℂ)) = (Real.pi : ℂ) / 2 by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  simp only [rot, gateT, Matrix.diagonal_apply_eq, Matrix.of_apply, if_true, ite_true, hI]
  intro h
  have h2 := congrArg Complex.re h
  simp [Complex.exp_re] at h2
  have h3 : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

lemma cnot_ne_t : Gate.ofMatrix2 cnot ≠ tGate := by
  intro h
  have := congrArg Gate.arity h
  simp [Gate.ofMatrix2, tGate, Gate.ofMatrix1] at this

lemma tCount_append {N : ℕ} (c₁ c₂ : UCircuit N) : tCount (c₁ ++ c₂) = tCount c₁ + tCount c₂ := by
  simp [tCount, List.countP_append]

lemma tCount_layerX {N : ℕ} (L : List (Fin N)) : tCount (layerX L) = 0 := by
  classical
  unfold tCount
  rw [List.countP_eq_zero]
  intro g hg
  simp only [layerX, List.mem_flatMap] at hg
  obtain ⟨q, _, hq⟩ := hg
  simp only [Xc, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [decide_eq_true_eq]
  rcases hq with h | h | h | h <;> subst h
  · exact hadamard_ne_t
  · exact rot_ne_t
  · exact rot_ne_t
  · exact hadamard_ne_t

/-! ### CNOT -/

/-- A two-qubit matrix as a matrix on `Qubits 2`. -/
def M2 (C : Matrix (Bool × Bool) (Bool × Bool) ℂ) : Matrix (Qubits 2) (Qubits 2) ℂ :=
  fun u v => C (u 0, u 1) (v 0, v 1)

/-- The two-wire embedding `(a, t)`. -/
def wires2 {N : ℕ} (a t : Fin N) (hat : a ≠ t) : Fin 2 ↪ Fin N :=
  ⟨![a, t], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hat
    · exact absurd hij.symm hat
    · rfl⟩

/-- The CNOT map on basis states (control `a`, target `t`). -/
def cnotMap {N : ℕ} (a t : Fin N) (z : Qubits N) : Qubits N :=
  fun j => xor (z j) (decide (j = t) && z a)

lemma range_wires2 {N : ℕ} (a t : Fin N) (hat : a ≠ t) (i : Fin N) :
    i ∈ Set.range (wires2 a t hat) ↔ i = a ∨ i = t := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · left; exact hj.symm
    · right; exact hj.symm
  · rintro (h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩

lemma embedOp_cnot {N : ℕ} (a t : Fin N) (hat : a ≠ t) :
    embedOp (M2 cnot) (wires2 a t hat) = PM (cnotMap a t) := by
  classical
  ext y z
  simp only [embedOp, Matrix.of_apply, PM, M2, cnot, Function.comp_apply]
  have h0 : (wires2 a t hat) 0 = a := rfl
  have h1 : (wires2 a t hat) 1 = t := rfl
  simp only [h0, h1]
  have hca : cnotMap a t z a = z a := by simp [cnotMap, hat]
  have hct : cnotMap a t z t = xor (z t) (z a) := by simp [cnotMap]
  have hco : ∀ j, j ≠ a → j ≠ t → cnotMap a t z j = z j := fun j _ hjt => by simp [cnotMap, hjt]
  by_cases hoff : ∀ i : Fin N, i ∉ Set.range (wires2 a t hat) → y i = z i
  · rw [if_pos hoff]
    by_cases hc : y a = z a ∧ y t = xor (z t) (z a)
    · rw [if_pos hc]
      refine (if_pos ?_).symm
      funext j
      by_cases hja : j = a
      · subst hja; rw [hca]; exact hc.1
      · by_cases hjt : j = t
        · subst hjt; rw [hct]; exact hc.2
        · rw [hco j hja hjt]
          exact hoff j (fun h => by rcases (range_wires2 a t hat j).mp h with h' | h' <;> contradiction)
    · rw [if_neg hc]
      refine (if_neg ?_).symm
      intro h
      apply hc
      exact ⟨by rw [h, hca], by rw [h, hct]⟩
  · rw [if_neg hoff]
    refine (if_neg ?_).symm
    intro h
    apply hoff
    intro i hi
    have hia : i ≠ a := fun h' => hi ((range_wires2 a t hat i).mpr (Or.inl h'))
    have hit : i ≠ t := fun h' => hi ((range_wires2 a t hat i).mpr (Or.inr h'))
    rw [h, hco i hia hit]

lemma cnot_mem : Gate.ofMatrix2 cnot ∈ CliffT := Or.inl (by simp [CliffordT])

lemma cnot_unitary {N : ℕ} (a t : Fin N) (hat : a ≠ t) :
    Circuit.unitary ([cnotApp cnot_mem a t hat] : UCircuit N) = PM (cnotMap a t) := by
  show embedOp (M2 cnot) (wires2 a t hat) * 1 = _
  rw [mul_one, embedOp_cnot]

/-- CNOTs from control `a` onto every wire of a list. -/
noncomputable def layerC {N : ℕ} (a : Fin N) (L : List (Fin N)) : UCircuit N :=
  L.flatMap fun t => if hat : a = t then [] else [cnotApp cnot_mem a t hat]

lemma layerC_unitary {N : ℕ} (a : Fin N) (L : List (Fin N)) (hL : L.Nodup) (ha : a ∉ L) :
    Circuit.unitary (layerC a L) = PM (fun z j => xor (z j) (decide (j ∈ L) && z a)) := by
  induction L with
  | nil =>
    have : (fun (z : Qubits N) (j : Fin N) => xor (z j) (decide (j ∈ ([] : List (Fin N))) && z a)) = id := by
      funext z j; simp
    rw [this, PM_id]; rfl
  | cons t L ih =>
    rw [List.nodup_cons] at hL
    have hat : a ≠ t := fun h => ha (h ▸ List.mem_cons_self)
    have haL : a ∉ L := fun h => ha (List.mem_cons_of_mem _ h)
    have e : layerC a (t :: L) = [cnotApp cnot_mem a t hat] ++ layerC a L := by
      simp [layerC, List.flatMap_cons, hat]
    rw [e, unitary_append, ih hL.2 haL, cnot_unitary, PM_mul]
    congr 1
    funext z j
    simp only [Function.comp_apply, cnotMap]
    have hza : xor (z a) (decide (a = t) && z a) = z a := by simp [hat]
    rw [hza]
    by_cases hjt : j = t
    · subst hjt; simp [hL.1]
    · simp [hjt]

lemma tCount_layerC {N : ℕ} (a : Fin N) (L : List (Fin N)) : tCount (layerC a L) = 0 := by
  classical
  unfold tCount
  rw [List.countP_eq_zero]
  intro g hg
  simp only [layerC, List.mem_flatMap] at hg
  obtain ⟨t, _, ht⟩ := hg
  split_ifs at ht with hat
  · simp at ht
  · simp only [List.mem_singleton] at ht
    subst ht
    simp only [decide_eq_true_eq]
    exact cnot_ne_t

/-! ### Registers -/

/-- The output wire `i`. -/
def outW {n m a : ℕ} (i : Fin m) : Fin (n + m + a) := Fin.castAdd a (Fin.natAdd n i)

/-- The address wire `j`. -/
def addrW {n m a : ℕ} (j : Fin n) : Fin (n + m + a) := Fin.castAdd a (Fin.castAdd m j)

lemma outW_inj {n m a : ℕ} : Function.Injective (outW (n := n) (m := m) (a := a)) := by
  intro i i' h
  simp only [outW, Fin.ext_iff, Fin.coe_castAdd, Fin.coe_natAdd] at h
  exact Fin.ext (by omega)

/-- The output wires selected by a pattern. -/
def outList {n m a : ℕ} (c : Qubits m) : List (Fin (n + m + a)) :=
  ((List.finRange m).filter fun i => c i).map outW

lemma outList_nodup {n m a : ℕ} (c : Qubits m) : (outList (n := n) (a := a) c).Nodup :=
  List.Nodup.map outW_inj ((List.nodup_finRange m).filter _)

lemma mem_outList {n m a : ℕ} (c : Qubits m) (j : Fin (n + m + a)) :
    j ∈ outList (n := n) (a := a) c ↔ ∃ i, c i = true ∧ outW i = j := by
  simp [outList]

lemma flip_reg3 {n m a : ℕ} (c : Qubits m) (x : Qubits n) (z : Qubits m) (w : Qubits a) :
    flipSet (fun j => decide (j ∈ outList (n := n) (a := a) c)) (reg3 x z w) =
      reg3 x (fun i => xor (z i) (c i)) w := by
  funext j
  simp only [flipSet, reg3]
  refine Fin.addCases (fun j₁ => ?_) (fun k => ?_) j
  · refine Fin.addCases (fun j₀ => ?_) (fun i => ?_) j₁
    · have hn : Fin.castAdd a (Fin.castAdd m j₀) ∉ outList (n := n) (a := a) c := by
        rw [mem_outList]
        rintro ⟨i, _, hi⟩
        simp only [outW, Fin.ext_iff, Fin.coe_castAdd, Fin.coe_natAdd] at hi
        omega
      simp only [Fin.append_left, hn, decide_false, Bool.xor_false]
    · have hm : (Fin.castAdd a (Fin.natAdd n i) ∈ outList (n := n) (a := a) c) ↔ c i = true := by
        rw [mem_outList]
        constructor
        · rintro ⟨i', hc, hi'⟩
          have := outW_inj hi'
          rw [← this]; exact hc
        · intro hc; exact ⟨i, hc, rfl⟩
      simp only [Fin.append_left, Fin.append_right]
      by_cases hc : c i = true
      · rw [decide_eq_true (hm.mpr hc), hc]
      · rw [decide_eq_false (fun h => hc (hm.mp h))]
        simp only [Bool.not_eq_true] at hc
        rw [hc]
  · have hn : Fin.natAdd (n + m) k ∉ outList (n := n) (a := a) c := by
      rw [mem_outList]
      rintro ⟨i, _, hi⟩
      simp only [outW, Fin.ext_iff, Fin.coe_castAdd, Fin.coe_natAdd] at hi
      omega
    simp only [Fin.append_right, hn, decide_false, Bool.xor_false]

lemma addr_not_out {n m a : ℕ} (c : Qubits m) (j : Fin n) :
    addrW (m := m) (a := a) j ∉ outList (n := n) (a := a) c := by
  rw [mem_outList]
  rintro ⟨i, _, hi⟩
  simp only [outW, addrW, Fin.ext_iff, Fin.coe_castAdd, Fin.coe_natAdd] at hi
  omega

lemma cnot_reg3 {n m a : ℕ} (c : Qubits m) (j₀ : Fin n) (x : Qubits n) (z : Qubits m)
    (w : Qubits a) :
    (fun (j : Fin (n + m + a)) => xor (reg3 x z w j)
      (decide (j ∈ outList (n := n) (a := a) c) && reg3 x z w (addrW j₀))) =
      reg3 x (fun i => xor (z i) (c i && x j₀)) w := by
  have hx : reg3 x z w (addrW j₀) = x j₀ := by
    simp only [reg3, addrW, Fin.append_left]
  rw [hx]
  have key := flip_reg3 (n := n) (a := a) (fun i => c i && x j₀) x z w
  funext j
  have := congrFun key j
  simp only [flipSet] at this
  rw [← this]
  congr 1
  by_cases hx0 : x j₀ = true
  · simp only [hx0, Bool.and_true]
  · simp only [Bool.not_eq_true] at hx0
    simp only [hx0, Bool.and_false]
    rw [decide_eq_false]
    rw [mem_outList]
    rintro ⟨i, hi, _⟩
    simp at hi

lemma PM_mul_apply {q : ℕ} (f : Qubits q → Qubits q) (U : Matrix (Qubits q) (Qubits q) ℂ)
    (y z v₀ : Qubits q) (hU : ∀ v, U v z = if v = v₀ then 1 else 0) :
    (PM f * U) y z = if y = f v₀ then 1 else 0 := by
  simp only [Matrix.mul_apply, PM, hU, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single v₀]
  · simp
  · intro b _ hb; rw [if_neg hb]
  · simp

/-! ### The T-count bound -/

lemma sq_le_four_pow : ∀ n : ℕ, n ^ 2 ≤ 4 * 2 ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | (k + 4) => by
    have ih := sq_le_four_pow (k + 3)
    have e1 : (k + 4) ^ 2 = k ^ 2 + 8 * k + 16 := by ring
    have e2 : 2 * (k + 3) ^ 2 = 2 * k ^ 2 + 12 * k + 18 := by ring
    have h1 : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
      rw [e1, e2]
      have : 0 ≤ k ^ 2 := Nat.zero_le _
      omega
    calc (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := h1
      _ ≤ 2 * (4 * 2 ^ (k + 3)) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (k + 4) := by ring

lemma logb_le_two_mul (y : ℝ) (hy : 0 < y) : Real.logb 2 y ≤ 2 * y := by
  unfold Real.logb
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl := Real.log_le_sub_one_of_pos hy
  by_cases hneg : Real.log y < 0
  · have : Real.log y / Real.log 2 < 0 := div_neg_of_neg_of_pos hneg (by linarith)
    linarith
  · push_neg at hneg
    rw [div_le_iff₀ (by linarith)]
    nlinarith

lemma tbound (n m s : ℕ) (hm : 1 ≤ m) (hs2 : 2 ≤ s) (hsN : (s : ℝ) ≤ 2 ^ n) (C₂ T : ℝ)
    (hC : 0 < C₂)
    (hT : T ≤ C₂ * (n + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s)))))) :
    T ≤ 5 * C₂ * min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * m)) := by
  have hN1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs2' : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hs0 : (0 : ℝ) < s := by linarith
  set N : ℝ := 2 ^ n with hNdef
  set M := min N (Real.sqrt (N * m)) with hM
  have hsqN : Real.sqrt N ≤ M := by
    apply le_min
    · rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    · exact Real.sqrt_le_sqrt (by nlinarith)
  have hn : (n : ℝ) ≤ 2 * Real.sqrt N := by
    have h4 : ((n : ℝ)) ^ 2 ≤ 4 * N := by
      have := sq_le_four_pow n
      rw [hNdef]
      exact_mod_cast this
    have h2 : Real.sqrt (4 * N) = 2 * Real.sqrt N := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]
    exact Real.le_sqrt_of_sq_le h4
  have hL : (s : ℝ) * Real.logb 2 ((2 : ℝ) ^ (n + 1) / s) ≤ 4 * N := by
    have hy : (0 : ℝ) < (2 : ℝ) ^ (n + 1) / s := by positivity
    have := logb_le_two_mul _ hy
    calc (s : ℝ) * Real.logb 2 ((2 : ℝ) ^ (n + 1) / s) ≤ s * (2 * ((2 : ℝ) ^ (n + 1) / s)) :=
          mul_le_mul_of_nonneg_left this hs0.le
      _ = 4 * N := by rw [hNdef]; field_simp; ring
  have hin : (s : ℝ) * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s)) ≤ 5 * (N * m) := by
    have h1 : (s : ℝ) * m ≤ N * m := mul_le_mul_of_nonneg_right hsN (by linarith)
    have h2 : 4 * N ≤ 4 * (N * m) := by nlinarith
    nlinarith
  have hsq : Real.sqrt ((s : ℝ) * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))) ≤
      3 * Real.sqrt (N * m) := by
    calc Real.sqrt ((s : ℝ) * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s)))
        ≤ Real.sqrt (5 * (N * m)) := Real.sqrt_le_sqrt hin
      _ = Real.sqrt 5 * Real.sqrt (N * m) := Real.sqrt_mul (by norm_num) _
      _ ≤ 3 * Real.sqrt (N * m) := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hmin : min (s : ℝ) (Real.sqrt ((s : ℝ) * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s)))) ≤
      3 * M := by
    have h1 := min_le_min hsN hsq
    have h2 : min N (3 * Real.sqrt (N * m)) ≤ 3 * M := by
      rw [hM]
      rcases le_total N (Real.sqrt (N * m)) with h | h
      · rw [min_eq_left h]
        exact le_trans (min_le_left _ _) (by linarith)
      · rw [min_eq_right h]
        exact min_le_right _ _
    exact le_trans h1 h2
  calc T ≤ C₂ * (n + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))))) := hT
    _ ≤ C₂ * (2 * M + 3 * M) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        linarith
    _ = 5 * C₂ * M := by ring

lemma card_supp_le {n m : ℕ} (d : DataVec n m) : ((supp d).card : ℝ) ≤ 2 ^ n := by
  have h := Finset.card_le_univ (supp d)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact_mod_cast h

lemma card_supp_not {n m : ℕ} (hm : 0 < m) (hn : 2 ≤ n) (d : DataVec n m)
    (hs : ¬ 2 ≤ (supp d).card) : 2 ≤ (supp (fun x i => !(d x i))).card := by
  classical
  have hsub : Finset.univ.filter (fun x => d x = zeros m) ⊆ supp (fun x i => !(d x i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have := congrFun h ⟨0, hm⟩
    rw [hx] at this
    simp [zeros] at this
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun x : Qubits n => d x = zeros m)
  have hsupp : (Finset.univ.filter fun x : Qubits n => ¬ d x = zeros m) = supp d := by
    ext x; simp [supp]
  rw [hsupp, Finset.card_univ] at hsum
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have := Finset.card_le_card hsub
  omega

end A8C27

open SparseTCount QAlgorithms A8C27 in
/-- Corollary 2.7 (arXiv:2607.28260v2, p. 12). Given an `n`-bit address and `m`-bit data values,
the dense QROM `O_d` can be implemented exactly by a unitary Clifford+T circuit (with clean
ancillas) using `O(min{2^n, √(2^n m)})` T gates, with an absolute constant. -/
theorem solution :
    ∃ C : ℝ, ∀ (n m : ℕ) (d : DataVec n m),
      ∃ (a : ℕ) (W : UCircuit (n + m + a)), IsExactQROMCircuit W d Set.univ ∧
        (tCount W : ℝ) ≤ C * min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * m)) := by
  obtain ⟨C₂, hC₂, k, h32, -⟩ := SparseTCount.theorem_3_2
  refine ⟨5 * C₂, ?_⟩
  intro n m d
  have hmin0 : 0 ≤ min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * m)) :=
    le_min (by positivity) (Real.sqrt_nonneg _)
  have hC0 : 0 ≤ 5 * C₂ * min ((2 : ℝ) ^ n) (Real.sqrt ((2 : ℝ) ^ n * m)) :=
    mul_nonneg (by linarith) hmin0
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨0, [], ?_, ?_⟩
    · intro x _ y
      rw [unitary_nil]
      have hd : d x = zeros 0 := funext (fun i => Fin.elim0 i)
      rw [hd, Matrix.one_apply]
    · simp only [tCount, List.countP_nil, Nat.cast_zero]
      simpa using hC0
  · rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with hn | hn | hn
    · subst hn
      refine ⟨0, layerX (outList (n := 0) (a := 0) (d (fun i => Fin.elim0 i))), ?_, ?_⟩
      · intro x _ y
        have hx : x = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
        rw [layerX_unitary _ (outList_nodup _)]
        simp only [PM]
        rw [flip_reg3]
        have : (fun i => xor (zeros m i) (d (fun i => Fin.elim0 i) i)) = d x := by
          funext i; simp [zeros, hx]
        rw [this]
      · rw [tCount_layerX]; simpa using hC0
    · subst hn
      refine ⟨0, layerX (outList (n := 1) (a := 0) (d (fun _ => false))) ++
        layerC (addrW (m := m) (a := 0) 0)
          (outList (n := 1) (a := 0) (fun i => xor (d (fun _ => false) i) (d (fun _ => true) i))),
        ?_, ?_⟩
      · intro x _ y
        rw [unitary_append, layerC_unitary _ _ (outList_nodup _) (addr_not_out _ _),
          layerX_unitary _ (outList_nodup _)]
        rw [PM_mul_apply _ _ y _ (flipSet (fun j => decide (j ∈ outList (n := 1) (a := 0)
          (d (fun _ => false)))) (reg3 x (zeros m) (zeros 0))) (fun v => rfl)]
        rw [flip_reg3, cnot_reg3]
        have : (fun i => xor (xor (zeros m i) (d (fun _ => false) i))
            (xor (d (fun _ => false) i) (d (fun _ => true) i) && x 0)) = d x := by
          funext i
          cases hx0 : x 0
          · have hx : x = fun _ => false := by
              funext j; fin_cases j; exact hx0
            rw [hx]; simp [zeros]
          · have hx : x = fun _ => true := by
              funext j; fin_cases j; exact hx0
            rw [hx]; simp [zeros]
        rw [this]
      · rw [tCount_append, tCount_layerX, tCount_layerC]; simpa using hC0
    · by_cases hs : 2 ≤ (supp d).card
      · obtain ⟨a, W, hW, hT, -⟩ := h32 n m (supp d) d rfl hs
        exact ⟨a, W, hW, tbound n m (supp d).card hm hs (card_supp_le d) C₂ _ hC₂ hT⟩
      · have hcard := card_supp_not hm hn d hs
        obtain ⟨a, W', hW', hT', -⟩ := h32 n m (supp (fun x i => !(d x i))) (fun x i => !(d x i))
          rfl hcard
        refine ⟨a, W' ++ layerX (outList (n := n) (a := a) (fun _ => true)), ?_, ?_⟩
        · intro x _ y
          rw [unitary_append, layerX_unitary _ (outList_nodup _)]
          rw [PM_mul_apply _ _ y _ (reg3 x (fun i => !(d x i)) (zeros a))
            (fun v => hW' x trivial v)]
          rw [flip_reg3]
          have : (fun i => xor (!(d x i)) true) = d x := by funext i; simp
          rw [this]
        · rw [tCount_append, tCount_layerX, add_zero]
          exact tbound n m _ hm hcard (card_supp_le _) C₂ _ hC₂ hT'
