-- Prove2me | solution 1 for LindbladStructLearn.Urs.Ef_univ_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:23.78815+00:00
-- url     : https://prove2.me/submissions/2d9b747e-febb-4446-89e4-e503ea5a02ad

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Theorems.hex_2f.hex_f8.Thm_LindbladStructLearn_Urs_Ef_split
import Theorems.hex_5e.hex_ac.Thm_LindbladStructLearn_Urs_Ef_Wt_bound

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.comp_length (st : Stmt) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]
  | loop x y b ih => simp [Stmt.comp, Stmt.len, ih]
  | ite x y a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_mul {n : ℕ} (a b : Fin n → Op Bool) :
    tens a * tens b = tens (fun i => a i * b i) := by
  ext x z
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp [Finset.prod_mul_distrib]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_conjTranspose {n : ℕ} (a : Fin n → Op Bool) :
    (tens a)ᴴ = tens (fun i => (a i)ᴴ) := by
  ext x y
  simp [tens, Matrix.conjTranspose_apply]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_trace {n : ℕ} (a : Fin n → Op Bool) :
    (tens a).trace = ∏ i, (a i).trace := by
  simp only [Matrix.trace, Matrix.diag, tens]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma ntr_tens {n : ℕ} (a : Fin n → Op Bool) :
    ntr (tens a) = ∏ i, (a i).trace / 2 := by
  rw [ntr, tens_trace, Finset.prod_div_distrib]
  simp
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma pauliMatrix_eq_tens {n : ℕ} (p : Pauli n) :
    pauliMatrix p = tens (fun i => onePauli (p i)) := rfl
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma onePauli_conjTranspose (a : Fin 4) : (onePauli a)ᴴ = onePauli a := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;> simp [onePauli, Matrix.conjTranspose_apply]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma onePauli_zero : onePauli 0 = 1 := by
  ext x y; cases x <;> cases y <;> simp [onePauli]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma trace_onePauli_mul (a c : Fin 4) :
    (onePauli a * onePauli c).trace = if a = c then 2 else 0 := by
  fin_cases a <;> fin_cases c <;>
    simp [onePauli, Matrix.trace, Matrix.mul_apply] <;> norm_num
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma mem_support_iff (p : Pauli n) (i : Fin n) : i ∈ support p ↔ p i ≠ 0 := by
  simp [support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_conjTranspose (P : Pauli n) : (pauliMatrix P)ᴴ = pauliMatrix P := by
  rw [pauliMatrix_eq_tens, tens_conjTranspose]
  simp_rw [onePauli_conjTranspose]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Stmt2.comp_length (st : Stmt2) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]
  | loop x y b ih => simp [Stmt2.comp, Stmt2.len, ih]
  | ite x y a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
  | iteR r a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma loop_rule2 {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec2 b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec2.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec2.loopStep hc hb he, ?_⟩
    nlinarith
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.loop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT) (T * (cost + 2) + 1) := by
  obtain ⟨sT, m, hT, he, hm⟩ := loop_rule2 Inv T cost (fun j hj s hs => by
    obtain ⟨hc, s1, m, he, hm, hi⟩ := hstep j hj s hs
    exact ⟨hc, s1, m, he, hm, hi⟩) hend s h0
  exact ⟨tick sT, m, he, hm, sT, hT, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_zero : pauliMatrix (0 : Pauli n) = 1 := by
  rw [pauliMatrix_eq_tens]
  simp only [Pi.zero_apply, onePauli_zero]
  ext x y
  simp only [tens, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_sub {I : Type*} [Fintype I] [DecidableEq I] (g h : Super I I) (X : Op I) :
    applySuper (g - h) X = applySuper g X - applySuper h X := by
  ext i j
  simp [applySuper, sub_mul, Finset.sum_sub_distrib]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_eq_mulVec (g : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) (i j : Qubits n) :
    applySuper g X i j = Matrix.mulVec g (fun p => X p.1 p.2) (i, j) := by
  simp [applySuper, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_mul (g h : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) :
    applySuper (g * h) X = applySuper g (applySuper h X) := by
  ext i j
  rw [applySuper_eq_mulVec, applySuper_eq_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  funext p
  rw [applySuper_eq_mulVec]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_pauli_eq' (Q R : Pauli n) : ntr (pauliMatrix Q * pauliMatrix R) = if Q = R then 1 else 0 := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul, ntr_tens]
  simp only [trace_onePauli_mul]
  by_cases h : Q = R
  · rw [if_pos h]; subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, Q i ≠ R i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi]; simp)
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.mono {X : Op (Qubits n)} {m m' : ℕ} {B B' : ℝ} (h : PB X m B) (hm : m ≤ m') (hB : B ≤ B') :
    PB X m' B' := by
  obtain ⟨c, hX, hb, hs⟩ := h
  exact ⟨c, hX, hb.trans hB, fun R hR => (hs R hR).trans hm⟩
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma applySuper_lr (a b X : Op (Qubits n)) : applySuper (leftRight a b) X = a * X * b := by
  ext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma Wt_insert (Z : Finset V → ℂ) {a : V} {X : Finset V} (ha : a ∉ X) :
    Wt Z (insert a X) = Wt (fun Y => Z (insert a Y)) X - Wt Z X := by
  unfold Wt
  rw [Finset.sum_powerset_insert ha, sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hY' := Finset.mem_powerset.1 hY
    have : insert a X \ Y = insert a (X \ Y) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩; · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨Or.inl rfl, fun h => ha (hY' h)⟩
        · exact ⟨Or.inr h1, h2⟩
    rw [this, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_sdiff.1 h).1), pow_succ]
    ring
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hY' := Finset.mem_powerset.1 hY
    have : insert a X \ insert a Y = X \ Y := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · subst h; exact ha h1
        · exact h2 h
    rw [this]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma moebius (T : Finset V) : ∀ Z : Finset V → ℂ, ∑ X ∈ T.powerset, Wt Z X = Z T := by
  induction T using Finset.induction_on with
  | empty => intro Z; simp [Wt]
  | insert a T ha ih =>
    intro Z
    rw [Finset.sum_powerset_insert ha]
    have h2 : ∑ X ∈ T.powerset, Wt Z (insert a X) =
        ∑ X ∈ T.powerset, (Wt (fun Y => Z (insert a Y)) X - Wt Z X) := by
      refine Finset.sum_congr rfl fun X hX => ?_
      exact Wt_insert Z (fun h => ha (Finset.mem_powerset.1 hX h))
    rw [h2, Finset.sum_sub_distrib, ih Z, ih (fun Y => Z (insert a Y))]
    ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma sum_powerset_union {M : Type*} [AddCommMonoid M] {A B : Finset V} (hd : Disjoint A B)
    (g : Finset V → M) :
    ∑ Y ∈ (A ∪ B).powerset, g Y = ∑ Y1 ∈ A.powerset, ∑ Y2 ∈ B.powerset, g (Y1 ∪ Y2) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun Y => (Y ∩ A, Y ∩ B)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro Y hY
    simp only [Finset.mem_product, Finset.mem_powerset] at hY ⊢
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have h1 : (p.1 ∪ p.2) ∩ A = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hp.1]
      have : p.2 ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.1
        ((hd.symm.mono_left hp.2))
      rw [this, Finset.union_empty]
    have h2 : (p.1 ∪ p.2) ∩ B = p.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hp.2]
      have : p.1 ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.1 (hd.mono_left hp.1)
      rw [this, Finset.empty_union]
    simp [h1, h2]
  · intro Y hY
    simp only [Finset.mem_powerset] at hY
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hY]
  · intro p _; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma ntr_pauliMatrix (R : Pauli n) : ntr (pauliMatrix R) = if R = 0 then 1 else 0 := by
  have := ntr_pauli_eq' R 0
  rwa [pauliMatrix_zero, mul_one] at this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma ntr_one' : ntr (1 : Op (Qubits n)) = 1 := by
  rw [← pauliMatrix_zero, ntr_pauliMatrix, if_pos rfl]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma Wt_mul2 {N Z : Finset V → ℂ} {A B : Finset V} (hd : Disjoint A B)
    (hN : ∀ A' ⊆ A, ∀ B' ⊆ B, N (A' ∪ B') = N A' * Z B') : Wt N (A ∪ B) = Wt N A * Wt Z B := by
  unfold Wt
  rw [sum_powerset_union hd, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun Y1 hY1 => Finset.sum_congr rfl fun Y2 hY2 => ?_
  rw [Finset.mem_powerset] at hY1 hY2
  have hd' : Disjoint (A \ Y1) (B \ Y2) := hd.mono Finset.sdiff_subset Finset.sdiff_subset
  have e : (A ∪ B) \ (Y1 ∪ Y2) = (A \ Y1) ∪ (B \ Y2) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, fun h => h2 (Or.inl h)⟩
      · exact Or.inr ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨Or.inl h1, ?_⟩
        rintro (h | h)
        · exact h2 h
        · exact Finset.disjoint_left.1 hd h1 (hY2 h)
      · refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · exact Finset.disjoint_left.1 hd (hY1 h) h1
        · exact h2 h
  rw [e, Finset.card_union_of_disjoint hd', pow_add, hN Y1 hY1 Y2 hY2]
  ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma Wt_const_one {B : Finset ι} (hB : B.Nonempty) : Wt (fun _ => (1 : ℂ)) B = 0 := by
  unfold Wt
  have := Finset.prod_add (fun _ : ι => (1 : ℂ)) (fun _ => (-1 : ℂ)) B
  simp only [Finset.prod_const_one, Finset.prod_const, one_mul, add_neg_cancel] at this
  rw [zero_pow (Finset.card_ne_zero.2 hB)] at this
  simp only [mul_one]
  exact this.symm
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma Wt_factor_zero (T : Finset ι → ℂ) (X X1 : Finset ι) (hX1 : X1 ⊆ X) (hne : (X \ X1).Nonempty)
    (hT : ∀ A ⊆ X1, ∀ B ⊆ X \ X1, T (A ∪ B) = T A) : Wt T X = 0 := by
  have hd : Disjoint X1 (X \ X1) := Finset.disjoint_sdiff
  have e : X = X1 ∪ (X \ X1) := (Finset.union_sdiff_of_subset hX1).symm
  rw [e, Wt_mul2 (Z := fun _ => (1 : ℂ)) hd (fun A hA B hB => by rw [hT A hA B hB, mul_one]),
    Wt_const_one hne, mul_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
lemma Rch.touch {X : Finset (Fin n)} {C : Finset ι} {c : ι} (h : Rch s X C c) :
    ∃ b ∈ C, ¬ Disjoint (s b) X := by
  induction h with
  | base hb hd => exact ⟨_, hb, hd⟩
  | step _ _ _ ih => exact ih
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
lemma rch_erase {X : Finset (Fin n)} {C : Finset ι} {f c : ι} (h : Rch s X C c) :
    c ≠ f → Rch s (X ∪ s f) (C.erase f) c := by
  induction h with
  | base hb hd =>
    intro hc
    exact Rch.base (Finset.mem_erase.2 ⟨hc, hb⟩) (fun h => hd (Finset.disjoint_union_right.1 h).1)
  | @step b c _ hcC hd ih =>
    intro hc
    by_cases hb : b = f
    · rw [hb] at hd
      exact Rch.base (Finset.mem_erase.2 ⟨hc, hcC⟩)
        (fun h => hd (Finset.disjoint_union_right.1 h).2.symm)
    · exact Rch.step (ih hb) (Finset.mem_erase.2 ⟨hc, hcC⟩) hd
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
lemma rch_insert {X : Finset (Fin n)} {C : Finset ι} {f c : ι} (hf : ¬ Disjoint (s f) X)
    (h : Rch s (X ∪ s f) C c) : Rch s X (insert f C) c := by
  have hfR : Rch s X (insert f C) f := Rch.base (Finset.mem_insert_self _ _) hf
  induction h with
  | base hb hd =>
    rw [Finset.disjoint_union_right, not_and_or] at hd
    rcases hd with hd | hd
    · exact Rch.base (Finset.mem_insert_of_mem hb) hd
    · exact Rch.step hfR (Finset.mem_insert_of_mem hb) (fun h => hd h.symm)
  | step _ hcC hd ih => exact Rch.step ih (Finset.mem_insert_of_mem hcC) hd
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
lemma anch_insert_iff {X : Finset (Fin n)} {C : Finset ι} {f : ι} (hf : ¬ Disjoint (s f) X)
    (hfC : f ∉ C) : Anch s X (insert f C) ↔ Anch s (X ∪ s f) C := by
  constructor
  · intro h b hb
    have hbf : b ≠ f := fun e => hfC (e ▸ hb)
    have := rch_erase (h b (Finset.mem_insert_of_mem hb)) hbf
    rwa [Finset.erase_insert hfC] at this
  · intro h b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact Rch.base (Finset.mem_insert_self _ _) hf
    · exact rch_insert hf (h b hb)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
variable (s)
theorem anch_sum_le (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (k : ℕ) (hk : ∀ b, (s b).card ≤ k) (G : ℝ)
    (hG : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), w b ≤ G) (a : ℝ)
    (ha : Real.exp (a * k * G) ≤ a) (X : Finset (Fin n)) (Av : Finset ι) :
    ∑ C ∈ Av.powerset.filter (Anch s X), ∏ b ∈ C, w b ≤
      Real.exp (a * ∑ b ∈ Av.filter (fun b => ¬ Disjoint (s b) X), w b) := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
  induction Av using Finset.strongInduction generalizing X with
  | H Av ih =>
    by_cases hex : ∃ f ∈ Av, ¬ Disjoint (s f) X
    · obtain ⟨f, hfA, hf⟩ := hex
      set A := Av.erase f with hA
      have hAv : Av = insert f A := (Finset.insert_erase hfA).symm
      have hfA' : f ∉ A := by rw [hA]; simp
      have hAs : A ⊂ Av := Finset.erase_ssubset hfA
      have ih1 := ih A hAs X
      have ih2 := ih A hAs (X ∪ s f)
      have hsum : ∑ C ∈ Av.powerset.filter (Anch s X), ∏ b ∈ C, w b =
          ∑ C ∈ A.powerset.filter (Anch s X), ∏ b ∈ C, w b +
            w f * ∑ C ∈ A.powerset.filter (Anch s (X ∪ s f)), ∏ b ∈ C, w b := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, hAv,
          Finset.sum_powerset_insert hfA', Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun C hC => ?_
        have hfC : f ∉ C := fun h => hfA' (Finset.mem_powerset.1 hC h)
        rw [anch_insert_iff hf hfC, Finset.prod_insert hfC]
        split_ifs <;> simp
      have hW : ∑ b ∈ Av.filter (fun b => ¬ Disjoint (s b) X), w b =
          w f + ∑ b ∈ A.filter (fun b => ¬ Disjoint (s b) X), w b := by
        rw [hAv, Finset.filter_insert, if_pos hf,
          Finset.sum_insert (fun h => hfA' (Finset.mem_filter.1 h).1)]
      have hG0 : 0 ≤ G := by
        obtain ⟨j, hj, -⟩ := Finset.not_disjoint_iff.1 hf
        exact le_trans (Finset.sum_nonneg fun b _ => hw b) (hG j)
      have hnn : ∀ b j, 0 ≤ (if j ∈ s b then w b else 0) := fun b j => by
        split_ifs
        · exact hw b
        · exact le_refl _
      have htouch : ∑ b ∈ A.filter (fun b => ¬ Disjoint (s b) (s f)), w b ≤ k * G := by
        calc ∑ b ∈ A.filter (fun b => ¬ Disjoint (s b) (s f)), w b
            ≤ ∑ b ∈ A.filter (fun b => ¬ Disjoint (s b) (s f)),
                ∑ j ∈ s f, (if j ∈ s b then w b else 0) := by
              refine Finset.sum_le_sum fun b hb => ?_
              obtain ⟨j, hjb, hjf⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 hb).2
              have e : (if j ∈ s b then w b else 0) = w b := if_pos hjb
              calc w b = (if j ∈ s b then w b else 0) := e.symm
                _ ≤ _ := Finset.single_le_sum (f := fun j => if j ∈ s b then w b else 0)
                  (fun j _ => hnn b j) hjf
          _ ≤ ∑ b, ∑ j ∈ s f, (if j ∈ s b then w b else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun b _ _ => Finset.sum_nonneg fun j _ => hnn b j)
          _ = ∑ j ∈ s f, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), w b := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_filter]
          _ ≤ ∑ j ∈ s f, G := Finset.sum_le_sum fun j _ => hG j
          _ = (s f).card * G := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ k * G := mul_le_mul_of_nonneg_right (by exact_mod_cast hk f) hG0
      set F1 := A.filter (fun b => ¬ Disjoint (s b) X) with hF1
      set F2 := A.filter (fun b => ¬ Disjoint (s b) (s f)) with hF2
      have hW2 : ∑ b ∈ A.filter (fun b => ¬ Disjoint (s b) (X ∪ s f)), w b ≤
          ∑ b ∈ F1, w b + k * G := by
        have hsub : A.filter (fun b => ¬ Disjoint (s b) (X ∪ s f)) ⊆ F1 ∪ F2 := by
          intro b hb
          rw [Finset.mem_filter, Finset.disjoint_union_right, not_and_or] at hb
          rw [Finset.mem_union, hF1, hF2, Finset.mem_filter, Finset.mem_filter]
          tauto
        have key : ∑ b ∈ F1 ∪ F2, w b + ∑ b ∈ F1 ∩ F2, w b = ∑ b ∈ F1, w b + ∑ b ∈ F2, w b :=
          Finset.sum_union_inter
        have h0 : 0 ≤ ∑ b ∈ F1 ∩ F2, w b := Finset.sum_nonneg fun b _ => hw b
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hw b)
        linarith
      rw [hsum, hW]
      have hwf := hw f
      have e2 : ∑ C ∈ A.powerset.filter (Anch s (X ∪ s f)), ∏ b ∈ C, w b ≤
          Real.exp (a * ∑ b ∈ F1, w b) * Real.exp (a * k * G) := by
        refine ih2.trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hW2 ha0.le
        linarith
      have hexp := Real.add_one_le_exp (a * w f)
      have hE := Real.exp_pos (a * ∑ b ∈ F1, w b)
      calc _ ≤ Real.exp (a * ∑ b ∈ F1, w b) +
            w f * (Real.exp (a * ∑ b ∈ F1, w b) * Real.exp (a * k * G)) :=
            add_le_add ih1 (mul_le_mul_of_nonneg_left e2 hwf)
        _ ≤ Real.exp (a * ∑ b ∈ F1, w b) + w f * (Real.exp (a * ∑ b ∈ F1, w b) * a) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hE.le) hwf)
        _ = Real.exp (a * ∑ b ∈ F1, w b) * (1 + a * w f) := by ring
        _ ≤ Real.exp (a * ∑ b ∈ F1, w b) * Real.exp (a * w f) :=
            mul_le_mul_of_nonneg_left (by linarith) hE.le
        _ = Real.exp (a * (w f + ∑ b ∈ F1, w b)) := by rw [← Real.exp_add]; congr 1; ring
    · push Not at hex
      have hfil : Av.powerset.filter (Anch s X) = {∅} := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨hC, hAn⟩
          by_contra hne
          obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hne
          obtain ⟨c, hc, hcX⟩ := (hAn b hb).touch
          exact hcX (hex c (hC hc))
        · rintro rfl
          exact ⟨Finset.empty_subset _, fun b hb => by simp at hb⟩
      have hfil2 : Av.filter (fun b => ¬ Disjoint (s b) X) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b hb
        exact not_not.2 (hex b hb)
      rw [hfil, hfil2]
      simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma applySuper_oneD (X : Op (Qubits n)) : applySuper (1 : Super (Qubits n) (Qubits n)) X = X := by
  funext i j
  simp only [applySuper, Matrix.one_apply, Prod.ext_iff]
  rw [Finset.sum_eq_single i (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  rw [Finset.sum_eq_single j (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma applySuper_Lt (P : Pauli n × Pauli n) (X : Op (Qubits n)) :
    applySuper (Lt P) X = pauliMatrix P.1 * X * pauliMatrix P.2 -
      (1 / 2 : ℂ) • (pauliMatrix P.2 * pauliMatrix P.1 * X + X * (pauliMatrix P.2 * pauliMatrix P.1)) := by
  rw [Lt, applySuper_sub, applySuper_smul, applySuper_add, applySuper_lr, applySuper_lr, applySuper_lr,
    Matrix.mul_one, Matrix.one_mul]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma chi_conjTranspose (P1 P2 R : Pauli n) :
    (chi P1 P2 (pauliMatrix R))ᴴ = pauliMatrix P2 * pauliMatrix R * pauliMatrix P1 := by
  simp only [chi, Matrix.conjTranspose_mul, pauliMatrix_conjTranspose, mul_assoc]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma ntr_sub' (a b : Op (Qubits n)) : ntr (a - b) = ntr a - ntr b := by
  simp [ntr, Matrix.trace_sub, sub_div]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma Lt_mem_Ann (P : Pauli n × Pauli n) : Lt P ∈ Ann := by
  intro X
  rw [applySuper_Lt, ntr_sub', ntr_smul, ntr_add]
  have e1 : ntr (pauliMatrix P.1 * X * pauliMatrix P.2) = ntr (pauliMatrix P.2 * pauliMatrix P.1 * X) := by
    unfold ntr; rw [Matrix.trace_mul_comm, ← mul_assoc]
  have e2 : ntr (X * (pauliMatrix P.2 * pauliMatrix P.1)) = ntr (pauliMatrix P.2 * pauliMatrix P.1 * X) := by
    unfold ntr; rw [Matrix.trace_mul_comm]
  rw [e1, e2]; ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma mul_mem_Ann {g : Super (Qubits n) (Qubits n)} (hg : g ∈ Ann) (h : Super (Qubits n) (Qubits n)) :
    g * h ∈ Ann := fun X => by rw [applySuper_mul]; exact hg _
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma exp_sub_one_mem_Ann {g : Super (Qubits n) (Qubits n)} (hg : g ∈ Ann) :
    NormedSpace.exp g - 1 ∈ Ann := by
  let _ : NormedRing (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedAlgebra
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) g
  have hc : IsClosed ((Ann (n := n)) : Set (Super (Qubits n) (Qubits n))) :=
    Submodule.closed_of_finiteDimensional (Ann (n := n))
  have ht := ((Filter.tendsto_add_atTop_iff_nat 1).2 h1.tendsto_sum_nat).sub_const 1
  refine hc.mem_of_tendsto ht (Filter.Eventually.of_forall fun m => ?_)
  simp only [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    add_sub_cancel_right]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [pow_succ']; exact mul_mem_Ann hg _
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma Ef_triv (T : ι → Pauli n × Pauli n) (t : ℝ) (y : ι → ℂ) (Y : Finset ι) :
    Ef T t y Y (0, 0) = 1 := by
  have hL : (t : ℂ) • Lsum T y Y ∈ Ann :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Lt_mem_Ann _))
  have hE := exp_sub_one_mem_Ann hL
  have hs : pairSupport ((0, 0) : Pauli n × Pauli n) = ∅ := by
    simp [pairSupport, support_zero']
  have hp : paulisOn (∅ : Finset (Fin n)) = {0} := by
    ext R; simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.subset_empty, Finset.mem_singleton]
    constructor
    · intro h; funext i; by_contra hi
      have : i ∈ support R := (mem_support_iff _ _).2 hi
      rw [h] at this; simp at this
    · rintro rfl; exact support_zero'
  unfold Ef locFourier pauliAvg
  rw [hs, hp, Finset.sum_singleton, Finset.card_empty, pow_zero, div_one, chi_conjTranspose,
    pauliMatrix_zero, one_mul, mul_one, one_mul]
  have := hE 1
  rw [applySuper_sub, ntr_sub', applySuper_oneD, ntr_one', sub_eq_zero] at this
  exact this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma restrict_restrict (U V : Finset (Fin n)) (P : Pauli n) :
    restrict V (restrict U P) = restrict (U ∩ V) P := by
  funext i; simp only [restrict, Finset.mem_inter]; by_cases hU : i ∈ U <;> by_cases hV : i ∈ V <;> simp [hU, hV]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma rpair_rpair (U V : Finset (Fin n)) (Q : Pauli n × Pauli n) :
    rpair V (rpair U Q) = rpair (U ∩ V) Q := by
  simp only [rpair, restrict_restrict]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma restrict_eq_self {U : Finset (Fin n)} {P : Pauli n} (h : support P ⊆ U) : restrict U P = P := by
  funext i; simp only [restrict]; split_ifs with hi
  · rfl
  · by_contra hne; exact hi (h (by simp [support, Ne.symm hne, eq_comm]))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma rpair_eq_self {U : Finset (Fin n)} {Q : Pauli n × Pauli n} (h : pairSupport Q ⊆ U) :
    rpair U Q = Q := by
  have h1 : support Q.1 ⊆ U := fun i hi => h (Finset.mem_union_left _ hi)
  have h2 : support Q.2 ⊆ U := fun i hi => h (Finset.mem_union_right _ hi)
  simp only [rpair, restrict_eq_self h1, restrict_eq_self h2]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma rpair_eq_zero {U : Finset (Fin n)} {Q : Pauli n × Pauli n} (h : Disjoint U (pairSupport Q)) :
    rpair U Q = (0, 0) := by
  simp only [rpair, Prod.mk.injEq]
  constructor <;> funext i <;> simp only [restrict, Pi.zero_apply] <;> split_ifs with hi
  · by_contra hne
    exact Finset.disjoint_left.1 h hi (Finset.mem_union_left _ (by simp [support, hne]))
  · rfl
  · by_contra hne
    exact Finset.disjoint_left.1 h hi (Finset.mem_union_right _ (by simp [support, hne]))
  · rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma sub_tsupp {A : Finset ι} {a : ι} (ha : a ∈ A) : pairSupport (T a) ⊆ tsupp T A := by
  intro i hi; exact Finset.mem_biUnion.2 ⟨a, ha, hi⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_split_rpair (t : ℝ) (y : ι → ℂ) (A B : Finset ι) (hd : Disjoint A B) (V : Finset (Fin n))
    (hA : ∀ a ∈ A, pairSupport (T a) ⊆ V) (hB : ∀ b ∈ B, Disjoint (pairSupport (T b)) V)
    (U : Finset (Fin n)) (Q : Pauli n × Pauli n) :
    Ef T t y (A ∪ B) (rpair U Q) =
      Ef T t y A (rpair (U ∩ V) Q) * Ef T t y B (rpair (U \ V) Q) := by
  rw [Ef_split T t y A B hd V hA hB, rpair_rpair, rpair_rpair,
    show U ∩ (Finset.univ \ V) = U \ V by ext i; simp [Finset.mem_sdiff, Finset.mem_inter]]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] (T : ι → Pauli n × Pauli n)
lemma Wt_Ef_nonanch (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) (C : Finset ι)
    (hC : ¬ Anch (fun b => pairSupport (T b)) (pairSupport Q) C) :
    Wt (fun Y => Ef T t y Y Q) C = 0 := by
  classical
  let A := C.filter (fun b => Rch (fun b => pairSupport (T b)) (pairSupport Q) C b)
  have hAC : A ⊆ C := Finset.filter_subset _ _
  have hne : (C \ A).Nonempty := by
    unfold Anch at hC; push Not at hC
    obtain ⟨b, hb, hnr⟩ := hC
    exact ⟨b, Finset.mem_sdiff.2 ⟨hb, fun h => hnr (Finset.mem_filter.1 h).2⟩⟩
  let V := tsupp T A ∪ pairSupport Q
  have hB : ∀ b ∈ C \ A, Disjoint (pairSupport (T b)) V := by
    intro b hb
    obtain ⟨hbC, hbA⟩ := Finset.mem_sdiff.1 hb
    have hnr : ¬ Rch (fun b => pairSupport (T b)) (pairSupport Q) C b :=
      fun h => hbA (Finset.mem_filter.2 ⟨hbC, h⟩)
    rw [Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro i hi hiA
      obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.1 hiA
      have hra : Rch (fun b => pairSupport (T b)) (pairSupport Q) C a := (Finset.mem_filter.1 ha).2
      exact hnr (Rch.step hra hbC (Finset.not_disjoint_iff.2 ⟨i, hia, hi⟩))
    · by_contra h; exact hnr (Rch.base hbC h)
  apply Wt_factor_zero _ C A hAC hne
  intro A' hA' B' hB'
  show Ef T t y (A' ∪ B') Q = Ef T t y A' Q
  have hd : Disjoint A' B' :=
    Finset.disjoint_of_subset_left hA' (Finset.disjoint_of_subset_right hB' Finset.disjoint_sdiff)
  have h := Ef_split_rpair T t y A' B' hd V
    (fun a ha => (sub_tsupp T (hA' ha)).trans Finset.subset_union_left)
    (fun b hb => hB b (hB' hb)) Finset.univ Q
  have e1 : rpair Finset.univ Q = Q := rpair_eq_self (Finset.subset_univ _)
  have e2 : rpair (Finset.univ ∩ V) Q = Q :=
    rpair_eq_self (fun i hi => Finset.mem_inter.2 ⟨Finset.mem_univ _, Finset.mem_union_right _ hi⟩)
  have e3 : rpair (Finset.univ \ V) Q = (0, 0) :=
    rpair_eq_zero (Finset.disjoint_left.2 fun i hi hiQ =>
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_union_right _ hiQ))
  rw [e1, e2, e3, Ef_triv, mul_one] at h
  exact h
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] (T : ι → Pauli n × Pauli n)
theorem Ef_univ_bound (k : ℕ) (hk : ∀ b, (pairSupport (T b)).card ≤ k) (t : ℝ) (ht : 0 ≤ t)
    (y : ι → ℂ) (G : ℝ)
    (hG : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ pairSupport (T b)),
      (Real.exp (2 * t * ‖y b‖) - 1) ≤ G)
    (a : ℝ) (ha : Real.exp (a * k * G) ≤ a) (Q : Pauli n × Pauli n) :
    ‖Ef T t y Finset.univ Q‖ ≤ Real.exp (a * (pairSupport Q).card * G) := by
  classical
  have hw : ∀ b, 0 ≤ Real.exp (2 * t * ‖y b‖) - 1 := fun b => by
    have : 0 ≤ 2 * t * ‖y b‖ := by positivity
    linarith [Real.add_one_le_exp (2 * t * ‖y b‖)]
  rw [← moebius Finset.univ (fun Y => Ef T t y Y Q)]
  have key : ∀ C ∈ (Finset.univ : Finset ι).powerset, ‖Wt (fun Y => Ef T t y Y Q) C‖ ≤
      if Anch (fun b => pairSupport (T b)) (pairSupport Q) C then
        ∏ b ∈ C, (Real.exp (2 * t * ‖y b‖) - 1) else 0 := by
    intro C _
    split_ifs with h
    · exact Ef_Wt_bound T t ht y Q C
    · rw [Wt_Ef_nonanch T t y Q C h, norm_zero]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [← Finset.sum_filter]
  refine (anch_sum_le (fun b => pairSupport (T b)) (fun b => Real.exp (2 * t * ‖y b‖) - 1) hw k hk
    G hG a ha (pairSupport Q) Finset.univ).trans ?_
  apply Real.exp_le_exp.2
  have ha0 : 0 ≤ a := (Real.exp_pos _).le.trans ha
  have hsum : ∑ b ∈ Finset.univ.filter (fun b => ¬ Disjoint (pairSupport (T b)) (pairSupport Q)),
      (Real.exp (2 * t * ‖y b‖) - 1) ≤
      ∑ j ∈ pairSupport Q, ∑ b ∈ Finset.univ.filter (fun b => j ∈ pairSupport (T b)),
        (Real.exp (2 * t * ‖y b‖) - 1) := by
    rw [Finset.sum_filter]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    have hnn : 0 ≤ ∑ j ∈ pairSupport Q,
        (if j ∈ pairSupport (T b) then Real.exp (2 * t * ‖y b‖) - 1 else 0) :=
      Finset.sum_nonneg fun j _ => by split_ifs; exacts [hw b, le_rfl]
    by_cases hb : Disjoint (pairSupport (T b)) (pairSupport Q)
    · rw [if_neg (not_not.2 hb)]; exact hnn
    · rw [if_pos hb]
      obtain ⟨j, hj1, hj2⟩ := Finset.not_disjoint_iff.1 hb
      have := Finset.single_le_sum
        (f := fun j => if j ∈ pairSupport (T b) then Real.exp (2 * t * ‖y b‖) - 1 else 0)
        (fun j _ => by split_ifs; exacts [hw b, le_rfl]) hj2
      simp only [hj1, if_true] at this
      exact this
  have hsum2 : ∑ j ∈ pairSupport Q, ∑ b ∈ Finset.univ.filter (fun b => j ∈ pairSupport (T b)),
      (Real.exp (2 * t * ‖y b‖) - 1) ≤ (pairSupport Q).card * G := by
    refine (Finset.sum_le_sum fun j _ => hG j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  calc a * ∑ b ∈ Finset.univ.filter (fun b => ¬ Disjoint (pairSupport (T b)) (pairSupport Q)),
        (Real.exp (2 * t * ‖y b‖) - 1)
      ≤ a * ((pairSupport Q).card * G) := mul_le_mul_of_nonneg_left (hsum.trans hsum2) ha0
    _ = a * (pairSupport Q).card * G := by ring
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
theorem _root_.solution :
    ∀ {n : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] (T : ι → Pauli n × Pauli n) (k : ℕ) (hk : ∀ b, (pairSupport (T b)).card ≤ k) (t : ℝ) (ht : 0 ≤ t)
    (y : ι → ℂ) (G : ℝ)
    (hG : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ pairSupport (T b)),
      (Real.exp (2 * t * ‖y b‖) - 1) ≤ G)
    (a : ℝ) (ha : Real.exp (a * k * G) ≤ a) (Q : Pauli n × Pauli n),
    ‖Ef T t y Finset.univ Q‖ ≤ Real.exp (a * (pairSupport Q).card * G) :=
  @LindbladStructLearn.Urs.Ef_univ_bound
end LindbladStructLearn.Urs
