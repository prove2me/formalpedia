-- Prove2me | solution 1 for LindbladStructLearn.Urs.Ef_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:49.164867+00:00
-- url     : https://prove2.me/submissions/f0f18b98-737d-4403-9f2f-456699adcdf7

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs


set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.single {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins)
    (hout : s.output = none) : DetRun P 1 s (dstep P s) :=
  ⟨fun i hi => by
    have : i = 0 := by omega
    subst this; exact ⟨hout, ins, hpc, hdet⟩, rfl⟩
end LindbladStructLearn.Mach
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
lemma onePauli_mul (a b : Fin 4) :
    onePauli a * onePauli b = letterPhase a b • onePauli (letterMul a b) := by
  ext x y
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;>
    simp [onePauli, letterPhase, letterMul, Matrix.mul_apply]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma tens_smul (c : Fin n → ℂ) (a : Fin n → Op Bool) :
    tens (fun i => c i • a i) = (∏ i, c i) • tens a := by
  ext x y
  simp [tens, Finset.prod_mul_distrib]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_mul (P Q : Pauli n) :
    pauliMatrix P * pauliMatrix Q = pauliPhase P Q • pauliMatrix (pauliProd P Q) := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul]
  simp_rw [onePauli_mul]
  rw [tens_smul]
  rfl
end LindbladStructLearn.AAux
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
lemma letterMul_self (x : Fin 4) : letterMul x x = 0 := by
  fin_cases x <;> simp [letterMul]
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterPhase_zero_left (x : Fin 4) : letterPhase 0 x = 1 := by
  fin_cases x <;> simp [letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterPhase_zero_right (x : Fin 4) : letterPhase x 0 = 1 := by
  fin_cases x <;> simp [letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_comm (a b : Fin 4) : letterMul a b = letterMul b a := by
  fin_cases a <;> fin_cases b <;> rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma support_pauliProd (P Q : Pauli n) : support (pauliProd P Q) ⊆ support P ∪ support Q := by
  intro i hi
  rw [mem_support_iff] at hi
  rw [Finset.mem_union, mem_support_iff, mem_support_iff]
  by_contra h
  push Not at h
  apply hi
  simp [pauliProd, h.1, h.2, letterMul_self]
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
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.smul {X : Op (Qubits n)} {m : ℕ} {B : ℝ} (h : PB X m B) (a : ℂ) : PB (a • X) m (‖a‖ * B) := by
  obtain ⟨c, hX, hb, hs⟩ := h
  refine ⟨fun R => a * c R, ?_, ?_, ?_⟩
  · rw [hX, Finset.smul_sum]; simp [smul_smul]
  · simp only [norm_mul]; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · intro R hR; exact hs R (right_ne_zero_of_mul hR)
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliProd_comm (P Q : Pauli n) : pauliProd P Q = pauliProd Q P := by
  funext i; simp [pauliProd, letterMul_comm]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliPhase_comm_of_disjoint (P R : Pauli n) (h : Disjoint (support P) (support R)) :
    pauliPhase P R = pauliPhase R P := by
  unfold pauliPhase
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hP : P i = 0
  · rw [hP, letterPhase_zero_left, letterPhase_zero_right]
  · have hR : R i = 0 := by
      by_contra hR
      exact Finset.disjoint_left.1 h ((mem_support_iff _ _).2 hP) ((mem_support_iff _ _).2 hR)
    rw [hR, letterPhase_zero_left, letterPhase_zero_right]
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma pauli_mem_OpOn {U : Finset (Fin n)} {R : Pauli n} (h : support R ⊆ U) :
    pauliMatrix R ∈ OpOn U :=
  Submodule.subset_span ⟨R, h, rfl⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma mul_mem_OpOn {U : Finset (Fin n)} {a b : Op (Qubits n)} (ha : a ∈ OpOn U)
    (hb : b ∈ OpOn U) : a * b ∈ OpOn U := by
  have h : OpOn U * OpOn U ≤ OpOn U := by
    unfold OpOn
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.2
    rintro _ ⟨x, ⟨R, hR, rfl⟩, y, ⟨R', hR', rfl⟩, rfl⟩
    show pauliMatrix R * pauliMatrix R' ∈ _
    rw [pauliMatrix_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, (support_pauliProd R R').trans (Finset.union_subset hR hR'), rfl⟩)
  exact h (Submodule.mul_mem_mul ha hb)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma letterMul_zero_left' (x : Fin 4) : letterMul 0 x = x := by
  fin_cases x <;> rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma letterMul_zero_right' (x : Fin 4) : letterMul x 0 = x := by
  fin_cases x <;> rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma pauli_disj {R R' : Pauli n} (h : Disjoint (support R) (support R')) :
    pauliMatrix R * pauliMatrix R' = pauliMatrix (pauliProd R R') ∧
      pauliMatrix R * pauliMatrix R' = pauliMatrix R' * pauliMatrix R ∧
      (pauliProd R R' = 0 ↔ R = 0 ∧ R' = 0) := by
  have hz : ∀ i, R i = 0 ∨ R' i = 0 := by
    intro i
    by_contra hc; push Not at hc
    exact Finset.disjoint_left.1 h ((mem_support_iff _ _).2 hc.1) ((mem_support_iff _ _).2 hc.2)
  have hph : pauliPhase R R' = 1 := by
    unfold pauliPhase
    refine Finset.prod_eq_one fun i _ => ?_
    rcases hz i with h0 | h0
    · rw [h0, letterPhase_zero_left]
    · rw [h0, letterPhase_zero_right]
  refine ⟨by rw [pauliMatrix_mul, hph, one_smul], ?_, ?_⟩
  · rw [pauliMatrix_mul, pauliMatrix_mul, pauliProd_comm R' R, pauliPhase_comm_of_disjoint _ _ h]
  · constructor
    · intro h0
      constructor <;> funext i <;> have := congrFun h0 i <;> simp only [pauliProd, Pi.zero_apply] at this ⊢
      · rcases hz i with h1 | h1
        · exact h1
        · rwa [h1, letterMul_zero_right'] at this
      · rcases hz i with h1 | h1
        · rwa [h1, letterMul_zero_left'] at this
        · exact h1
    · rintro ⟨rfl, rfl⟩; funext i; simp [pauliProd, letterMul_zero_left']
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
lemma ntr_mul_disj {U U' : Finset (Fin n)} (hU : Disjoint U U') {a b : Op (Qubits n)}
    (ha : a ∈ OpOn U) (hb : b ∈ OpOn U') : ntr (a * b) = ntr a * ntr b ∧ a * b = b * a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨R, hR, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨R', hR', rfl⟩ := hy
      have hd : Disjoint (support R) (support R') := hU.mono hR hR'
      obtain ⟨h1, h2, h3⟩ := pauli_disj hd
      refine ⟨?_, h2⟩
      rw [h1, ntr_pauliMatrix, ntr_pauliMatrix, ntr_pauliMatrix]
      by_cases hr : R = 0 <;> by_cases hr' : R' = 0
      · rw [if_pos (h3.2 ⟨hr, hr'⟩), if_pos hr, if_pos hr', one_mul]
      · rw [if_neg (fun h => hr' (h3.1 h).2), if_neg hr', mul_zero]
      · rw [if_neg (fun h => hr (h3.1 h).1), if_neg hr, zero_mul]
      · rw [if_neg (fun h => hr (h3.1 h).1), if_neg hr, zero_mul]
    | zero => simp [ntr]
    | add y y' _ _ hy hy' =>
      refine ⟨?_, by rw [mul_add, add_mul, hy.2, hy'.2]⟩
      rw [mul_add, ntr_add, ntr_add, hy.1, hy'.1, mul_add]
    | smul c y _ hy =>
      refine ⟨?_, by rw [mul_smul_comm, smul_mul_assoc, hy.2]⟩
      rw [mul_smul_comm, ntr_smul, ntr_smul, hy.1]; ring
  | zero => simp [ntr]
  | add x x' _ _ hx hx' =>
    refine ⟨?_, by rw [mul_add, add_mul, hx.2, hx'.2]⟩
    rw [add_mul, ntr_add, ntr_add, hx.1, hx'.1, add_mul]
  | smul c x _ hx =>
    refine ⟨?_, by rw [mul_smul_comm, smul_mul_assoc, hx.2]⟩
    rw [smul_mul_assoc, ntr_smul, ntr_smul, hx.1]; ring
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma aS_apply (g : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) : aS g X = applySuper g X := rfl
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
lemma pauli_linInd : LinearIndependent ℂ (fun R : Pauli n => pauliMatrix R) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun M => ntr (pauliMatrix i * M)) hg
  simp only [Finset.mul_sum, mul_smul_comm] at h
  rw [show ntr (pauliMatrix i * (0 : Op (Qubits n))) = 0 by simp [ntr]] at h
  have e : ∀ s : Finset (Pauli n), ntr (∑ j ∈ s, g j • (pauliMatrix i * pauliMatrix j)) =
      ∑ j ∈ s, g j * ntr (pauliMatrix i * pauliMatrix j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ntr]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ntr_add, ntr_smul, ih]
  rw [e] at h
  simp only [ntr_pauli_eq', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h
  exact h
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma pauli_span : Submodule.span ℂ (Set.range (fun R : Pauli n => pauliMatrix R)) = ⊤ := by
  apply pauli_linInd.span_eq_top_of_card_eq_finrank
  rw [Module.finrank_matrix]
  simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ]
  rw [← mul_pow, Module.finrank_self, mul_one]; norm_num
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma super_ext {g h : Super (Qubits n) (Qubits n)}
    (H : ∀ R : Pauli n, applySuper g (pauliMatrix R) = applySuper h (pauliMatrix R)) : g = h := by
  have hl : aS g = aS h := LinearMap.ext_on_range pauli_span H
  funext ij rs
  have := congrFun (congrFun (congrArg (fun f => f (Matrix.single rs.1 rs.2 (1 : ℂ))) hl) ij.1) ij.2
  simp only [aS_apply, applySuper] at this
  simpa [Matrix.single_apply, ite_and] using this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma comm_disj {U : Finset (Fin n)} {a b : Op (Qubits n)} (ha : a ∈ OpOn U)
    (hb : b ∈ OpOn (Finset.univ \ U)) : a * b = b * a :=
  (ntr_mul_disj Finset.disjoint_sdiff ha hb).2
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma compl_compl' (U : Finset (Fin n)) : Finset.univ \ (Finset.univ \ U) = U := by
  ext i; simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma one_mem_Loc (U : Finset (Fin n)) : (1 : Super (Qubits n) (Qubits n)) ∈ Loc U :=
  ⟨fun X hX => by rw [applySuper_oneD]; exact hX, fun X _ Z _ => by rw [applySuper_oneD, applySuper_oneD]⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma mul_mem_Loc {U : Finset (Fin n)} {g h : Super (Qubits n) (Qubits n)} (hg : g ∈ Loc U)
    (hh : h ∈ Loc U) : g * h ∈ Loc U := by
  refine ⟨fun X hX => ?_, fun X hX Z hZ => ?_⟩
  · rw [applySuper_mul]; exact hg.1 _ (hh.1 X hX)
  · rw [applySuper_mul, applySuper_mul, hh.2 X hX Z hZ, hg.2 _ (hh.1 X hX) Z hZ]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma pow_mem_Loc {U : Finset (Fin n)} {g : Super (Qubits n) (Qubits n)} (hg : g ∈ Loc U) (m : ℕ) :
    g ^ m ∈ Loc U := by
  induction m with
  | zero => rw [pow_zero]; exact one_mem_Loc U
  | succ m ih => rw [pow_succ]; exact mul_mem_Loc ih hg
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma exp_mem_Loc {U : Finset (Fin n)} {g : Super (Qubits n) (Qubits n)} (hg : g ∈ Loc U) :
    NormedSpace.exp g ∈ Loc U := by
  let _ : NormedRing (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedAlgebra
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) g
  have hc : IsClosed (Loc U : Set (Super (Qubits n) (Qubits n))) :=
    Submodule.closed_of_finiteDimensional _
  refine hc.mem_of_tendsto h1.tendsto_sum_nat (Filter.Eventually.of_forall fun m => ?_)
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (pow_mem_Loc hg j)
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
lemma Lt_mem_Loc {U : Finset (Fin n)} {P : Pauli n × Pauli n} (hP : pairSupport P ⊆ U) :
    Lt P ∈ Loc U := by
  have h1 : pauliMatrix P.1 ∈ OpOn U :=
    pauli_mem_OpOn (Finset.subset_union_left.trans hP)
  have h2 : pauliMatrix P.2 ∈ OpOn U :=
    pauli_mem_OpOn (Finset.subset_union_right.trans hP)
  have h21 := mul_mem_OpOn h2 h1
  refine ⟨fun X hX => ?_, fun X hX Z hZ => ?_⟩
  · rw [applySuper_Lt]
    refine Submodule.sub_mem _ (mul_mem_OpOn (mul_mem_OpOn h1 hX) h2) (Submodule.smul_mem _ _ ?_)
    exact Submodule.add_mem _ (mul_mem_OpOn h21 hX) (mul_mem_OpOn hX h21)
  · rw [applySuper_Lt, applySuper_Lt]
    have c2 : Z * pauliMatrix P.2 = pauliMatrix P.2 * Z := (comm_disj h2 hZ).symm
    have c21 : Z * (pauliMatrix P.2 * pauliMatrix P.1) = (pauliMatrix P.2 * pauliMatrix P.1) * Z :=
      (comm_disj h21 hZ).symm
    have c21' : Z * (pauliMatrix P.2 * pauliMatrix P.1) = pauliMatrix P.2 * (pauliMatrix P.1 * Z) := by
      rw [c21, mul_assoc]
    rw [Matrix.sub_mul, smul_mul_assoc, Matrix.add_mul]
    simp only [mul_assoc]
    rw [c2, c21']
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma Lsum_mem_Loc (T : ι → Pauli n × Pauli n) (y : ι → ℂ) {Y : Finset ι} {U : Finset (Fin n)}
    (hY : ∀ b ∈ Y, pairSupport (T b) ⊆ U) : Lsum T y Y ∈ Loc U :=
  Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Lt_mem_Loc (hY b hb))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma Loc_mul_apply {U : Finset (Fin n)} {g h : Super (Qubits n) (Qubits n)} (hg : g ∈ Loc U)
    (hh : h ∈ Loc (Finset.univ \ U)) {a b : Op (Qubits n)} (ha : a ∈ OpOn U)
    (hb : b ∈ OpOn (Finset.univ \ U)) :
    applySuper (g * h) (a * b) = applySuper g a * applySuper h b ∧
      applySuper (h * g) (a * b) = applySuper g a * applySuper h b := by
  have ha' : a ∈ OpOn (Finset.univ \ (Finset.univ \ U)) := by rw [compl_compl']; exact ha
  have hga' : applySuper g a ∈ OpOn (Finset.univ \ (Finset.univ \ U)) := by
    rw [compl_compl']; exact hg.1 a ha
  constructor
  · rw [applySuper_mul, comm_disj ha hb, hh.2 b hb a ha', ← comm_disj ha (hh.1 b hb),
      hg.2 a ha _ (hh.1 b hb)]
  · rw [applySuper_mul, hg.2 a ha b hb, comm_disj (hg.1 a ha) hb, hh.2 b hb _ hga',
      comm_disj (hg.1 a ha) (hh.1 b hb)]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma Loc_comm {U : Finset (Fin n)} {g h : Super (Qubits n) (Qubits n)} (hg : g ∈ Loc U)
    (hh : h ∈ Loc (Finset.univ \ U)) : Commute g h := by
  show g * h = h * g
  apply super_ext
  intro R
  have e : pauliMatrix R = pauliMatrix (restrict U R) * pauliMatrix (restrict (Finset.univ \ U) R) := by
    rw [(pauli_disj (R := restrict U R) (R' := restrict (Finset.univ \ U) R) ?_).1]
    · congr 1; funext i; by_cases hi : i ∈ U <;>
        simp [restrict, pauliProd, hi, letterMul_zero_left', letterMul_zero_right']
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [mem_support_iff, restrict] at h1 h2
      by_cases hi : i ∈ U
      · exact h2 (by simp [hi])
      · exact h1 (by simp [hi])
  have hsa : support (restrict U R) ⊆ U := by
    intro i hi; simp only [mem_support_iff, restrict] at hi; by_contra h; exact hi (by simp [h])
  have hsb : support (restrict (Finset.univ \ U) R) ⊆ Finset.univ \ U := by
    intro i hi; simp only [mem_support_iff, restrict] at hi; by_contra h; exact hi (by simp [h])
  have key := Loc_mul_apply hg hh (pauli_mem_OpOn hsa) (pauli_mem_OpOn hsb)
  rw [e, key.1, key.2]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma support_restrict (U : Finset (Fin n)) (R : Pauli n) : support (restrict U R) = support R ∩ U := by
  ext i; by_cases hi : i ∈ U <;> simp [mem_support_iff, restrict, hi]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma pairSupport_rpair (U : Finset (Fin n)) (Q : Pauli n × Pauli n) :
    pairSupport (rpair U Q) = pairSupport Q ∩ U := by
  simp only [pairSupport, rpair, support_restrict, Finset.union_inter_distrib_right]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma restrict_split (U : Finset (Fin n)) (R : Pauli n) :
    pauliMatrix R = pauliMatrix (restrict U R) * pauliMatrix (restrict (Finset.univ \ U) R) := by
  rw [(pauli_disj (R := restrict U R) (R' := restrict (Finset.univ \ U) R) ?_).1]
  · congr 1; funext i; by_cases hi : i ∈ U <;>
      simp [restrict, pauliProd, hi, letterMul_zero_left', letterMul_zero_right']
  · rw [support_restrict, support_restrict, Finset.disjoint_left]
    intro i h1 h2; simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; exact h2.2.2 h1.2
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma restrict_mem (U : Finset (Fin n)) (R : Pauli n) : pauliMatrix (restrict U R) ∈ OpOn U :=
  pauli_mem_OpOn (by rw [support_restrict]; exact Finset.inter_subset_right)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma mul3_disj {U : Finset (Fin n)} {x1 x2 x3 y1 y2 y3 : Op (Qubits n)} (h1 : x1 ∈ OpOn U)
    (h2 : x2 ∈ OpOn U) (h3 : x3 ∈ OpOn U) (k1 : y1 ∈ OpOn (Finset.univ \ U))
    (k2 : y2 ∈ OpOn (Finset.univ \ U)) (k3 : y3 ∈ OpOn (Finset.univ \ U)) :
    (x1 * y1) * (x2 * y2) * (x3 * y3) = (x1 * x2 * x3) * (y1 * y2 * y3) := by
  have c1 : y1 * x2 = x2 * y1 := (comm_disj h2 k1).symm
  have c2 : (y1 * y2) * x3 = x3 * (y1 * y2) := (comm_disj h3 (mul_mem_OpOn k1 k2)).symm
  calc (x1 * y1) * (x2 * y2) * (x3 * y3) = x1 * (y1 * x2) * y2 * (x3 * y3) := by
        simp only [mul_assoc]
    _ = x1 * x2 * ((y1 * y2) * x3) * y3 := by rw [c1]; simp only [mul_assoc]
    _ = _ := by rw [c2]; simp only [mul_assoc]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma mul2_disj {U : Finset (Fin n)} {x1 x2 y1 y2 : Op (Qubits n)}
    (h2 : x2 ∈ OpOn U) (k1 : y1 ∈ OpOn (Finset.univ \ U)) :
    (x1 * y1) * (x2 * y2) = (x1 * x2) * (y1 * y2) := by
  have c1 : y1 * x2 = x2 * y1 := (comm_disj h2 k1).symm
  calc (x1 * y1) * (x2 * y2) = x1 * (y1 * x2) * y2 := by simp only [mul_assoc]
    _ = _ := by rw [c1]; simp only [mul_assoc]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma sum_paulisOn_split (S U : Finset (Fin n)) (F G : Pauli n → ℂ) :
    ∑ R ∈ paulisOn S, F (restrict U R) * G (restrict (Finset.univ \ U) R) =
      (∑ a ∈ paulisOn (S ∩ U), F a) * ∑ b ∈ paulisOn (S \ U), G b := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun R => (restrict U R, restrict (Finset.univ \ U) R))
    (fun ab => fun i => if i ∈ U then ab.1 i else ab.2 i) ?_ ?_ ?_ ?_ ?_
  · intro R hR
    simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hR
    simp only [Finset.mem_coe, Finset.mem_product, paulisOn, Finset.mem_filter, Finset.mem_univ,
      true_and, support_restrict]
    constructor
    · exact Finset.inter_subset_inter_right hR
    · intro i hi; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hR hi.1, hi.2⟩
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_product, paulisOn, Finset.mem_filter, Finset.mem_univ,
      true_and] at hab ⊢
    intro i hi
    simp only [mem_support_iff] at hi
    by_cases hU : i ∈ U
    · rw [if_pos hU] at hi; exact (Finset.mem_inter.1 (hab.1 ((mem_support_iff _ _).2 hi))).1
    · rw [if_neg hU] at hi; exact (Finset.mem_sdiff.1 (hab.2 ((mem_support_iff _ _).2 hi))).1
  · intro R _; funext i; by_cases hU : i ∈ U <;> simp [restrict, hU]
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_product, paulisOn, Finset.mem_filter, Finset.mem_univ,
      true_and] at hab
    have ha : ∀ i, i ∉ U → a i = 0 := by
      intro i hi; by_contra h
      exact hi (Finset.mem_inter.1 (hab.1 ((mem_support_iff _ _).2 h))).2
    have hb : ∀ i, i ∈ U → b i = 0 := by
      intro i hi; by_contra h
      exact (Finset.mem_sdiff.1 (hab.2 ((mem_support_iff _ _).2 h))).2 hi
    simp only [Prod.mk.injEq]
    constructor <;> funext i <;> by_cases hU : i ∈ U <;> simp [restrict, hU, ha i, hb i]
  · intro R _; rfl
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
theorem Ef_split (T : ι → Pauli n × Pauli n) (t : ℝ) (y : ι → ℂ) (A B : Finset ι)
    (hd : Disjoint A B) (V : Finset (Fin n))
    (hA : ∀ a ∈ A, pairSupport (T a) ⊆ V) (hB : ∀ b ∈ B, Disjoint (pairSupport (T b)) V)
    (Q : Pauli n × Pauli n) :
    Ef T t y (A ∪ B) Q = Ef T t y A (rpair V Q) * Ef T t y B (rpair (Finset.univ \ V) Q) := by
  have hB' : ∀ b ∈ B, pairSupport (T b) ⊆ Finset.univ \ V := by
    intro b hb i hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact fun hv => Finset.disjoint_left.1 (hB b hb) hi hv
  set ΦA := NormedSpace.exp ((t : ℂ) • Lsum T y A) with hΦA
  set ΦB := NormedSpace.exp ((t : ℂ) • Lsum T y B) with hΦB
  have hgA : ΦA ∈ Loc V := exp_mem_Loc (Submodule.smul_mem _ _ (Lsum_mem_Loc T y hA))
  have hgB : ΦB ∈ Loc (Finset.univ \ V) :=
    exp_mem_Loc (Submodule.smul_mem _ _ (Lsum_mem_Loc T y hB'))
  have hcomm : Commute (Lsum T y A) (Lsum T y B) :=
    Loc_comm (Lsum_mem_Loc T y hA) (Lsum_mem_Loc T y hB')
  have hexp : NormedSpace.exp ((t : ℂ) • Lsum T y (A ∪ B)) = ΦA * ΦB := by
    rw [show Lsum T y (A ∪ B) = Lsum T y A + Lsum T y B from Finset.sum_union hd, smul_add]
    exact Matrix.exp_add_of_commute _ _ ((hcomm.smul_left _).smul_right _)
  have hf : ∀ R : Pauli n, ntr ((chi Q.1 Q.2 (pauliMatrix R))ᴴ * applySuper (ΦA * ΦB) (pauliMatrix R)) =
      ntr ((chi (rpair V Q).1 (rpair V Q).2 (pauliMatrix (restrict V R)))ᴴ *
          applySuper ΦA (pauliMatrix (restrict V R))) *
        ntr ((chi (rpair (Finset.univ \ V) Q).1 (rpair (Finset.univ \ V) Q).2
          (pauliMatrix (restrict (Finset.univ \ V) R)))ᴴ *
          applySuper ΦB (pauliMatrix (restrict (Finset.univ \ V) R))) := by
    intro R
    simp only [rpair, chi_conjTranspose]
    have ha := restrict_mem V R
    have hb := restrict_mem (Finset.univ \ V) R
    rw [restrict_split V R, (Loc_mul_apply hgA hgB ha hb).1, restrict_split V Q.2,
      restrict_split V Q.1]
    rw [mul3_disj (restrict_mem V Q.2) ha (restrict_mem V Q.1) (restrict_mem _ Q.2) hb
      (restrict_mem _ Q.1)]
    rw [mul2_disj (hgA.1 _ ha) (mul_mem_OpOn (mul_mem_OpOn (restrict_mem _ Q.2) hb)
      (restrict_mem _ Q.1))]
    exact (ntr_mul_disj Finset.disjoint_sdiff
      (mul_mem_OpOn (mul_mem_OpOn (mul_mem_OpOn (restrict_mem V Q.2) ha) (restrict_mem V Q.1))
        (hgA.1 _ ha))
      (mul_mem_OpOn (mul_mem_OpOn (mul_mem_OpOn (restrict_mem _ Q.2) hb) (restrict_mem _ Q.1))
        (hgB.1 _ hb))).1
  unfold Ef locFourier pauliAvg
  rw [hexp, pairSupport_rpair, pairSupport_rpair,
    show pairSupport Q ∩ (Finset.univ \ V) = pairSupport Q \ V by ext; simp]
  rw [Finset.sum_congr rfl (fun R _ => hf R)]
  rw [sum_paulisOn_split (pairSupport Q) V
    (fun a => ntr ((chi (rpair V Q).1 (rpair V Q).2 (pauliMatrix a))ᴴ * applySuper ΦA (pauliMatrix a)))
    (fun b => ntr ((chi (rpair (Finset.univ \ V) Q).1 (rpair (Finset.univ \ V) Q).2
      (pauliMatrix b))ᴴ * applySuper ΦB (pauliMatrix b)))]
  rw [div_mul_div_comm, ← pow_add, Finset.card_inter_add_card_sdiff]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma letterPhase_zero_left (b : Fin 4) : letterPhase 0 b = 1 := by
  fin_cases b <;> rfl
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
theorem _root_.solution :
    ∀ {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n) (t : ℝ) (y : ι → ℂ) (A B : Finset ι)
    (hd : Disjoint A B) (V : Finset (Fin n))
    (hA : ∀ a ∈ A, pairSupport (T a) ⊆ V) (hB : ∀ b ∈ B, Disjoint (pairSupport (T b)) V)
    (Q : Pauli n × Pauli n),
    Ef T t y (A ∪ B) Q = Ef T t y A (rpair V Q) * Ef T t y B (rpair (Finset.univ \ V) Q) :=
  @LindbladStructLearn.Urs.Ef_split
end LindbladStructLearn.Urs
