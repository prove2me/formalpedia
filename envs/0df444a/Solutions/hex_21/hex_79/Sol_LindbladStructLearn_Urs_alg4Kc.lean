-- Prove2me | solution 1 for LindbladStructLearn.Urs.alg4Kc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:30:04.192841+00:00
-- url     : https://prove2.me/submissions/69861b4c-6246-4ca6-918d-17c6b3f59189

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
import Theorems.hex_2f.hex_f8.Thm_LindbladStructLearn_Urs_Ef_split
import Theorems.hex_bc.hex_f3.Thm_LindbladStructLearn_Urs_Wt_Kf_split
import Theorems.hex_94.hex_75.Thm_LindbladStructLearn_Urs_anch_marked_le
import Theorems.hex_00.hex_71.Thm_LindbladStructLearn_Urs_Wt_Kf_diff
import Theorems.hex_ba.hex_4d.Thm_LindbladStructLearn_Urs_Kf_single
import Theorems.hex_6a.hex_5e.Thm_LindbladStructLearn_Urs_locFourier_I_eq
import Theorems.hex_3c.hex_4f.Thm_LindbladStructLearn_Urs_Ef_univ_bound
import Theorems.hex_9d.hex_d5.Thm_LindbladStructLearn_Urs_urs_lip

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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.left {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) : Placed P base l1 := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.right {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) :
    Placed P (base + l1.length) l2 := by
  intro i hi
  rw [add_assoc, h (l1.length + i) (by simp; omega), List.getElem?_append_right (by omega)]
  simp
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
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma twirl (M : Op Bool) :
    ∑ r : Fin 4, onePauli r * M * onePauli r = (2 * M.trace) • (1 : Op Bool) := by
  ext x y
  simp only [Fin.sum_univ_four, Matrix.add_apply]
  cases x <;> cases y <;>
    simp [onePauli, Matrix.mul_apply, Matrix.trace] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma single_avg (a b c d : Fin 4) :
    (∑ r : Fin 4, ((onePauli a * onePauli r * onePauli b)ᴴ *
        (onePauli c * onePauli r * onePauli d)).trace / 2) / 4 =
      if a = c ∧ b = d then 1 else 0 := by
  have key : ∀ r : Fin 4, ((onePauli a * onePauli r * onePauli b)ᴴ *
        (onePauli c * onePauli r * onePauli d)).trace =
      (onePauli r * (onePauli a * onePauli c) * onePauli r * (onePauli d * onePauli b)).trace := by
    intro r
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, onePauli_conjTranspose,
      onePauli_conjTranspose, onePauli_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (onePauli b)]
    simp only [Matrix.mul_assoc]
  simp_rw [key]
  rw [← Finset.sum_div, ← Matrix.trace_sum, ← Finset.sum_mul, twirl]
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_onePauli_mul, trace_onePauli_mul]
  by_cases h1 : a = c <;> by_cases h2 : b = d
  · subst h1; subst h2; simp; norm_num
  · have h2' : ¬ d = b := fun h => h2 h.symm
    simp [h1, h2, h2']
  · simp [h1, h2]
  · simp [h1, h2]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma paulisOn_eq_piFinset {n : ℕ} (S : Finset (Fin n)) :
    paulisOn S = Fintype.piFinset (fun i => if i ∈ S then (Finset.univ : Finset (Fin 4)) else {0}) := by
  ext R
  rw [paulisOn, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_univ, true_and, support, Finset.subset_iff, Finset.mem_filter]
  constructor
  · intro h i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, if_false, Finset.mem_singleton]
      by_contra hR
      exact hi (h hR)
  · intro h i hi
    by_contra hiS
    have := h i
    simp [hiS] at this
    exact hi this
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma pauliAvg_prod {n : ℕ} (S : Finset (Fin n)) (f : Fin n → Fin 4 → ℂ) :
    pauliAvg S (fun R => ∏ i, f i (R i)) =
      ∏ i, (if i ∈ S then (∑ r, f i r) / 4 else f i 0) := by
  rw [pauliAvg, paulisOn_eq_piFinset, ← Finset.prod_univ_sum]
  have h4 : (4 : ℂ) ^ S.card = ∏ i, (if i ∈ S then (4 : ℂ) else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [h4, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ S <;> simp [hi]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
theorem lemma_2_8_aux {n : ℕ} (P1 P2 Q1 Q2 : Pauli n) (S : Finset (Fin n))
    (hS : pairSupport (P1, P2) ⊆ S) :
    pauliAvg S (fun R => ntr ((chi P1 P2 (pauliMatrix R))ᴴ * chi Q1 Q2 (pauliMatrix R))) =
      if restrict S Q1 = P1 ∧ restrict S Q2 = P2 ∧ restrict Sᶜ Q1 = restrict Sᶜ Q2 then 1 else 0 := by
  have hP : ∀ i, i ∉ S → P1 i = 0 ∧ P2 i = 0 := by
    intro i hi
    constructor
    · by_contra h
      exact hi (hS (by simp [pairSupport, support, h]))
    · by_contra h
      exact hi (hS (by simp [pairSupport, support, h]))
  have hexpr : ∀ R : Pauli n, ntr ((chi P1 P2 (pauliMatrix R))ᴴ * chi Q1 Q2 (pauliMatrix R)) =
      ∏ i, ((onePauli (P1 i) * onePauli (R i) * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli (R i) * onePauli (Q2 i))).trace / 2 := by
    intro R
    simp only [chi, pauliMatrix_eq_tens, tens_mul, tens_conjTranspose, ntr_tens]
  simp_rw [hexpr]
  rw [pauliAvg_prod S (fun i r => ((onePauli (P1 i) * onePauli r * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli r * onePauli (Q2 i))).trace / 2)]
  have hfac : ∀ i, (if i ∈ S then (∑ r, ((onePauli (P1 i) * onePauli r * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli r * onePauli (Q2 i))).trace / 2) / 4 else
        ((onePauli (P1 i) * onePauli 0 * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli 0 * onePauli (Q2 i))).trace / 2) =
      if (if i ∈ S then (P1 i = Q1 i ∧ P2 i = Q2 i) else Q1 i = Q2 i) then 1 else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, if_true]
      exact single_avg _ _ _ _
    · simp only [hi, if_false]
      obtain ⟨h1, h2⟩ := hP i hi
      rw [h1, h2, onePauli_zero]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one]
      rw [trace_onePauli_mul]
      by_cases h : Q1 i = Q2 i <;> simp [h]
  simp_rw [hfac]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · funext i
      by_cases hi : i ∈ S
      · have := h i; simp [hi] at this; simp [restrict, hi, this.1]
      · simp [restrict, hi, (hP i hi).1]
    · funext i
      by_cases hi : i ∈ S
      · have := h i; simp [hi] at this; simp [restrict, hi, this.2]
      · simp [restrict, hi, (hP i hi).2]
    · funext i
      by_cases hi : i ∈ S
      · simp [restrict, hi]
      · have := h i; simp [hi] at this; simp [restrict, hi, this]
  · rintro ⟨h1, h2, h3⟩ i
    by_cases hi : i ∈ S
    · have e1 := congrFun h1 i
      have e2 := congrFun h2 i
      simp [restrict, hi] at e1 e2
      simp [hi, e1, e2]
    · have e3 := congrFun h3 i
      simp [restrict, hi] at e3
      simp [hi, e3]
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
lemma not_mem_support_iff (p : Pauli n) (i : Fin n) : i ∉ support p ↔ p i = 0 := by
  simp [support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma restrict_support_sub (S : Finset (Fin n)) (Q : Pauli n) : support (restrict S Q) ⊆ S := by
  intro i hi
  rw [mem_support_iff] at hi
  by_contra h
  exact hi (by simp [restrict, h])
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
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma mem_pairSupport_iff (P : Pauli n × Pauli n) (i : Fin n) :
    i ∈ pairSupport P ↔ P.1 i ≠ 0 ∨ P.2 i ≠ 0 := by
  simp [pairSupport, support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma not_mem_pairSupport_iff (P : Pauli n × Pauli n) (i : Fin n) :
    i ∉ pairSupport P ↔ P.1 i = 0 ∧ P.2 i = 0 := by
  simp [pairSupport, support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma confuses_iff (Q P : Pauli n × Pauli n) : confuses Q P ↔
    (∀ i ∈ pairSupport P, Q.1 i = P.1 i ∧ Q.2 i = P.2 i) ∧
      (∀ i ∉ pairSupport P, Q.1 i = Q.2 i) := by
  unfold confuses restrict
  simp only [funext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ⟨?_, ?_⟩, fun i hi => ?_⟩
    · have := h1 i; simpa [hi] using this
    · have := h2 i; simpa [hi] using this
    · have := h3 i; simpa [hi] using this
  · rintro ⟨h1, h3⟩
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ pairSupport P
      · simp [hi, (h1 i hi).1]
      · simp [hi, ((not_mem_pairSupport_iff P i).1 hi).1]
    · by_cases hi : i ∈ pairSupport P
      · simp [hi, (h1 i hi).2]
      · simp [hi, ((not_mem_pairSupport_iff P i).1 hi).2]
    · by_cases hi : i ∈ pairSupport P
      · simp [hi]
      · simp [hi, h3 i hi]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma confuses_refl (P : Pauli n × Pauli n) : confuses P P := by
  rw [confuses_iff]
  refine ⟨fun i _ => ⟨rfl, rfl⟩, fun i hi => ?_⟩
  rw [not_mem_pairSupport_iff] at hi
  rw [hi.1, hi.2]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma confuses_support {Q P : Pauli n × Pauli n} (h : confuses Q P) :
    pairSupport P ⊆ pairSupport Q := by
  intro i hi
  rw [confuses_iff] at h
  obtain ⟨e1, e2⟩ := h.1 i hi
  rw [mem_pairSupport_iff] at hi ⊢
  rw [e1, e2]; exact hi
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma confuses_trans {R Q P : Pauli n × Pauli n} (h1 : confuses R Q) (h2 : confuses Q P) :
    confuses R P := by
  have hs := confuses_support h2
  rw [confuses_iff] at h1 h2 ⊢
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b⟩ := h1.1 i (hs hi)
    obtain ⟨c, d⟩ := h2.1 i hi
    exact ⟨a.trans c, b.trans d⟩
  · by_cases hq : i ∈ pairSupport Q
    · obtain ⟨a, b⟩ := h1.1 i hq
      rw [a, b]; exact h2.2 i hi
    · exact h1.2 i hq
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma confuses_eq_of_support {Q P : Pauli n × Pauli n} (h : confuses Q P)
    (hs : pairSupport Q ⊆ pairSupport P) : Q = P := by
  rw [confuses_iff] at h
  ext : 1
  · funext i
    by_cases hi : i ∈ pairSupport P
    · exact (h.1 i hi).1
    · have hq : i ∉ pairSupport Q := fun hq => hi (hs hq)
      rw [((not_mem_pairSupport_iff Q i).1 hq).1, ((not_mem_pairSupport_iff P i).1 hi).1]
  · funext i
    by_cases hi : i ∈ pairSupport P
    · exact (h.1 i hi).2
    · have hq : i ∉ pairSupport Q := fun hq => hi (hs hq)
      rw [((not_mem_pairSupport_iff Q i).1 hq).2, ((not_mem_pairSupport_iff P i).1 hi).2]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma mid_support {a c : Pauli n × Pauli n} (h : confuses c a) {T : Finset (Fin n)}
    (hT : T ⊆ pairSupport c \ pairSupport a) :
    pairSupport (mid (pairSupport a ∪ T) c) = pairSupport a ∪ T := by
  have hs := confuses_support h
  rw [confuses_iff] at h
  ext i
  rw [mem_pairSupport_iff]
  simp only [mid]
  by_cases hA : i ∈ pairSupport a ∪ T
  · simp only [hA, if_true, iff_true]
    rcases Finset.mem_union.1 hA with ha | ht
    · rw [(h.1 i ha).1, (h.1 i ha).2]; exact (mem_pairSupport_iff a i).1 ha
    · have := hT ht
      rw [Finset.mem_sdiff] at this
      exact (mem_pairSupport_iff c i).1 this.1
  · simp [hA]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma mid_between {a c : Pauli n × Pauli n} (h : confuses c a) {T : Finset (Fin n)}
    (hT : T ⊆ pairSupport c \ pairSupport a) :
    confuses (mid (pairSupport a ∪ T) c) a ∧ confuses c (mid (pairSupport a ∪ T) c) := by
  have hsupp := mid_support h hT
  have h' := h
  rw [confuses_iff] at h'
  constructor
  · rw [confuses_iff]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [mid, Finset.mem_union, hi, true_or, if_true]
      exact h'.1 i hi
    · simp only [mid]
      by_cases ht : i ∈ pairSupport a ∪ T
      · simp only [ht, if_true]; exact h'.2 i hi
      · simp [ht]
  · rw [confuses_iff, hsupp]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [mid, if_pos hi]; simp
    · rw [Finset.mem_union, not_or] at hi
      exact h'.2 i hi.1
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma mid_eq {a b c : Pauli n × Pauli n} (h1 : confuses b a) (h2 : confuses c b) :
    mid (pairSupport a ∪ (pairSupport b \ pairSupport a)) c = b := by
  have hs := confuses_support h1
  rw [Finset.union_sdiff_of_subset hs]
  rw [confuses_iff] at h2
  ext : 1
  · funext i
    simp only [mid]
    by_cases hi : i ∈ pairSupport b
    · simp [hi, (h2.1 i hi).1]
    · simp [hi, ((not_mem_pairSupport_iff b i).1 hi).1]
  · funext i
    simp only [mid]
    by_cases hi : i ∈ pairSupport b
    · simp [hi, (h2.1 i hi).2]
    · simp [hi, ((not_mem_pairSupport_iff b i).1 hi).2]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
open Classical in
lemma mobius (a c : Pauli n × Pauli n) :
    ∑ b : Pauli n × Pauli n, (if confuses b a ∧ confuses c b then
      ((-1 : ℂ)) ^ ((pairSupport b).card - (pairSupport a).card) else 0) =
      if c = a then 1 else 0 := by
  classical
  by_cases h : confuses c a
  · rw [← Finset.sum_filter]
    have key : ∑ b ∈ Finset.univ.filter (fun b => confuses b a ∧ confuses c b),
        ((-1 : ℂ)) ^ ((pairSupport b).card - (pairSupport a).card) =
        ∑ T ∈ (pairSupport c \ pairSupport a).powerset, ((-1 : ℂ)) ^ T.card := by
      refine Finset.sum_bij' (fun b _ => pairSupport b \ pairSupport a)
        (fun T _ => mid (pairSupport a ∪ T) c) ?_ ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp only [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (confuses_support hb.2) le_rfl
      · intro T hT
        simp only [Finset.mem_powerset] at hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact mid_between h hT
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact mid_eq hb.1 hb.2
      · intro T hT
        simp only [Finset.mem_powerset] at hT
        rw [mid_support h hT]
        rw [Finset.union_sdiff_left]
        apply Finset.sdiff_eq_self_of_disjoint
        exact Finset.disjoint_of_subset_left hT Finset.sdiff_disjoint
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [Finset.card_sdiff_of_subset (confuses_support hb.1)]
    rw [key]
    have := congrArg (fun z : ℤ => (z : ℂ))
      (Finset.sum_powerset_neg_one_pow_card (x := pairSupport c \ pairSupport a))
    simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one] at this
    rw [this]
    by_cases hca : c = a
    · subst hca; simp
    · have hne : pairSupport c \ pairSupport a ≠ ∅ := by
        intro he
        apply hca
        apply confuses_eq_of_support h
        rw [Finset.sdiff_eq_empty_iff_subset] at he
        exact he
      simp [hne, hca]
  · have hca : c ≠ a := fun e => h (e ▸ confuses_refl c)
    rw [if_neg hca]
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h (confuses_trans h2 h1)
end LindbladStructLearn.AAux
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
lemma applySuper_leftRight {I : Type*} [Fintype I] [DecidableEq I] (a b X : Op I) :
    applySuper (leftRight a b) X = a * X * b := by
  ext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => ?_))
  ring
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
lemma lindbladSuper_eq (x : Pauli n × Pauli n → ℂ) :
    lindbladSuper x = ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0),
      x P • termSuper P := rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ext_single {k : ℕ} (b : Idx n k) (P : Pauli n × Pauli n) :
    ext (Pi.single b (1 : ℂ)) P = if P = b.1 then 1 else 0 := by
  unfold ext
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [Pi.single_apply, if_neg]
    intro e; apply h2; rw [← e]
  · exact absurd (h2 ▸ b.2) h1
  · rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma lindbladSuper_single {k : ℕ} (b : Idx n k) :
    lindbladSuper (ext (Pi.single b (1 : ℂ))) = termSuper b.1 := by
  rw [lindbladSuper_eq]
  rw [Finset.sum_eq_single b.1]
  · rw [ext_single, if_pos rfl, one_smul]
  · intro P _ hP
    rw [ext_single, if_neg hP, zero_smul]
  · intro h
    exfalso; apply h
    simp [b.2.1]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_termSuper (Q : Pauli n × Pauli n) (X : Op (Qubits n)) :
    applySuper (termSuper Q) X =
      chi Q.1 Q.2 X - ((1 / 2 : ℂ) * pauliPhase Q.2 Q.1) •
        (chi (pauliProd Q.2 Q.1) 0 X + chi 0 (pauliProd Q.2 Q.1) X) := by
  rw [termSuper, applySuper_sub, applySuper_smul, applySuper_add, applySuper_leftRight,
    applySuper_leftRight, applySuper_leftRight, pauliMatrix_mul]
  simp only [chi, pauliMatrix_zero, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_smul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliAvg_add (S : Finset (Fin n)) (f g : Pauli n → ℂ) :
    pauliAvg S (fun R => f R + g R) = pauliAvg S f + pauliAvg S g := by
  simp [pauliAvg, Finset.sum_add_distrib, add_div]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliAvg_sub (S : Finset (Fin n)) (f g : Pauli n → ℂ) :
    pauliAvg S (fun R => f R - g R) = pauliAvg S f - pauliAvg S g := by
  simp [pauliAvg, Finset.sum_sub_distrib, sub_div]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliAvg_mul (S : Finset (Fin n)) (c : ℂ) (f : Pauli n → ℂ) :
    pauliAvg S (fun R => c * f R) = c * pauliAvg S f := by
  rw [pauliAvg, pauliAvg, ← Finset.mul_sum, mul_div_assoc]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ntr_sub (A B : Op (Qubits n)) : ntr (A - B) = ntr A - ntr B := by
  simp [ntr, Matrix.trace_sub, sub_div]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma locChi (P Q : Pauli n × Pauli n) :
    pauliAvg (pairSupport P) (fun R =>
      ntr ((chi P.1 P.2 (pauliMatrix R))ᴴ * chi Q.1 Q.2 (pauliMatrix R))) =
      if confuses Q P then 1 else 0 := by
  rw [lemma_2_8_aux P.1 P.2 Q.1 Q.2 (pairSupport P) (by simp)]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma confuses_W0 (W : Pauli n) (a : Pauli n × Pauli n) :
    confuses (W, 0) a ↔ a.2 = 0 ∧ W = a.1 := by
  rw [confuses_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have ha2 : a.2 = 0 := by
      funext i
      by_cases hi : i ∈ pairSupport a
      · exact ((h1 i hi).2).symm
      · exact ((not_mem_pairSupport_iff a i).1 hi).2
    refine ⟨ha2, ?_⟩
    funext i
    by_cases hi : i ∈ pairSupport a
    · exact (h1 i hi).1
    · have e := h2 i hi
      simp only at e
      rw [e, ((not_mem_pairSupport_iff a i).1 hi).1]; rfl
  · rintro ⟨h1, h2⟩
    subst h2
    refine ⟨fun i _ => ⟨rfl, by simp [h1]⟩, fun i hi => ?_⟩
    exact ((not_mem_pairSupport_iff a i).1 hi).1
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma not_confuses_0W (W : Pauli n) (a : Pauli n × Pauli n) (ha : a.1 ≠ 0) :
    ¬ confuses (0, W) a := by
  rw [confuses_iff]
  rintro ⟨h1, _⟩
  apply ha
  funext i
  by_cases hi : i ∈ pairSupport a
  · exact ((h1 i hi).1).symm
  · exact ((not_mem_pairSupport_iff a i).1 hi).1
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma Amat_apply {k : ℕ} (a b : Idx n k) :
    Amat n k a b = (if confuses b.1 a.1 then 1 else 0) -
      (1 / 2 : ℂ) * (if a.1.2 = 0 ∧ pauliProd b.1.2 b.1.1 = a.1.1 then
        pauliPhase b.1.2 b.1.1 else 0) := by
  unfold Amat locFourier
  rw [lindbladSuper_single]
  simp_rw [applySuper_termSuper, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, ntr_sub,
    ntr_smul, ntr_add, mul_add]
  rw [pauliAvg_sub, pauliAvg_add, pauliAvg_mul, pauliAvg_mul, locChi a.1 b.1,
    locChi a.1 (pauliProd b.1.2 b.1.1, 0), locChi a.1 (0, pauliProd b.1.2 b.1.1)]
  rw [if_neg (not_confuses_0W _ _ a.2.1)]
  by_cases h : a.1.2 = 0 ∧ pauliProd b.1.2 b.1.1 = a.1.1
  · have hc : confuses (pauliProd b.1.2 b.1.1, 0) a.1 := (confuses_W0 _ _).2 ⟨h.1, h.2⟩
    simp only [if_pos hc, if_pos h]
    ring
  · have hc : ¬ confuses (pauliProd b.1.2 b.1.1, 0) a.1 := fun h' => h ((confuses_W0 _ _).1 h')
    simp only [if_neg hc, if_neg h]
    ring
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_eq_zero_iff (x y : Fin 4) : letterMul x y = 0 ↔ x = y := by
  fin_cases x <;> fin_cases y <;> simp [letterMul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_eq_iff (y x p : Fin 4) : letterMul y x = p ↔ y = letterMul p x := by
  fin_cases x <;> fin_cases y <;> fin_cases p <;> simp [letterMul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_zero_left (x : Fin 4) : letterMul 0 x = x := by
  fin_cases x <;> simp [letterMul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_zero_right (x : Fin 4) : letterMul x 0 = x := by
  fin_cases x <;> simp [letterMul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterPhase_self (x : Fin 4) : letterPhase x x = 1 := by
  fin_cases x <;> simp [letterPhase]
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterPhase_mul (p q : Fin 4) : letterPhase (letterMul p q) q = star (letterPhase p q) := by
  fin_cases p <;> fin_cases q <;> simp [letterPhase, letterMul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliProd_eq_zero_iff (P Q : Pauli n) : pauliProd P Q = 0 ↔ P = Q := by
  simp only [funext_iff, pauliProd, Pi.zero_apply, letterMul_eq_zero_iff]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliProd_eq_iff (Y X P : Pauli n) : pauliProd Y X = P ↔ Y = pauliProd P X := by
  simp only [funext_iff, pauliProd, letterMul_eq_iff]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}

lemma sum_Idx {k : ℕ} (f : Pauli n × Pauli n → ℂ)
    (hf : ∀ P : Pauli n × Pauli n, ¬ (P.1 ≠ 0 ∧ (pairSupport P).card ≤ k) → f P = 0) :
    ∑ b : Idx n k, f b.1 = ∑ P, f P := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun P : Pauli n × Pauli n =>
    P.1 ≠ 0 ∧ (pairSupport P).card ≤ k)) (by simp) f]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro P _ hP
  apply hf
  simpa using hP
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma sum_Idx_ite_eq {k : ℕ} (p : Pauli n × Pauli n) (v : ℂ) [∀ b : Idx n k, Decidable (b.1 = p)] :
    ∑ b : Idx n k, (if b.1 = p then v else 0) =
      if p.1 ≠ 0 ∧ (pairSupport p).card ≤ k then v else 0 := by
  classical
  split_ifs with hp
  · rw [Finset.sum_eq_single (⟨p, hp⟩ : Idx n k)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro e; apply hb; exact Subtype.ext e
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro e; apply hp; rw [← e]; exact b.2
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pairSupport_P0 (P : Pauli n) : pairSupport (P, 0) = support P := by
  ext i; simp [pairSupport, support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pairSupport_0P (P : Pauli n) : pairSupport (0, P) = support P := by
  ext i; simp [pairSupport, support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma confuses_P0_iff (P : Pauli n) (c : Pauli n × Pauli n) :
    confuses c (P, 0) ↔ c.2 = pauliProd P c.1 ∧ restrict (support P) c.1 = P := by
  rw [confuses_iff, pairSupport_P0]
  simp only [funext_iff, pauliProd, restrict]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ support P
      · rw [(h1 i hi).1, (h1 i hi).2, letterMul_self]; rfl
      · rw [(not_mem_support_iff P i).1 hi, letterMul_zero_left]; exact (h2 i hi).symm
    · by_cases hi : i ∈ support P
      · simp [hi, (h1 i hi).1]
      · simp [hi, (not_mem_support_iff P i).1 hi]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have e2 := h2 i
      simp only [hi, if_true] at e2
      refine ⟨e2, ?_⟩
      rw [h1 i, e2, letterMul_self]; rfl
    · rw [h1 i, (not_mem_support_iff P i).1 hi, letterMul_zero_left]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma confuses_0P_iff (P : Pauli n) (c : Pauli n × Pauli n) :
    confuses c (0, P) ↔ c.2 = pauliProd P c.1 ∧ restrict (support P) c.1 = 0 := by
  rw [confuses_iff, pairSupport_0P]
  simp only [funext_iff, pauliProd, restrict]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ support P
      · rw [(h1 i hi).1, (h1 i hi).2]; simp [letterMul_zero_right]
      · rw [(not_mem_support_iff P i).1 hi, letterMul_zero_left]; exact (h2 i hi).symm
    · by_cases hi : i ∈ support P
      · simp [hi, (h1 i hi).1]
      · simp [hi]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have e2 := h2 i
      simp only [hi, if_true] at e2
      refine ⟨e2, ?_⟩
      rw [h1 i, e2]; simp [letterMul_zero_right]
    · rw [h1 i, (not_mem_support_iff P i).1 hi, letterMul_zero_left]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pairSupport_QPQ (P Q : Pauli n) (hQ : support Q ⊆ support P) :
    pairSupport (Q, pauliProd P Q) = support P := by
  ext i
  rw [mem_pairSupport_iff, mem_support_iff]
  simp only [pauliProd]
  constructor
  · rintro (h | h)
    · exact (mem_support_iff P i).1 (hQ ((mem_support_iff Q i).2 h))
    · intro hp; apply h; rw [hp, letterMul_zero_left]
      exact (not_mem_support_iff Q i).1 (fun hq => (mem_support_iff P i).1 (hQ hq) hp)
  · intro hp
    by_cases hq : Q i = 0
    · right; rw [hq, letterMul_zero_right]; exact hp
    · left; exact hq
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma confuses_QPQ_iff (P Q : Pauli n) (hQ : support Q ⊆ support P) (c : Pauli n × Pauli n) :
    confuses c (Q, pauliProd P Q) ↔ c.2 = pauliProd P c.1 ∧ restrict (support P) c.1 = Q := by
  rw [confuses_iff, pairSupport_QPQ P Q hQ]
  simp only [funext_iff, pauliProd, restrict]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ support P
      · rw [(h1 i hi).1, (h1 i hi).2]
      · rw [(not_mem_support_iff P i).1 hi, letterMul_zero_left]; exact (h2 i hi).symm
    · by_cases hi : i ∈ support P
      · simp [hi, (h1 i hi).1]
      · simp only [hi, if_false]
        exact ((not_mem_support_iff Q i).1 (fun hq => hi (hQ hq))).symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have e2 := h2 i
      simp only [hi, if_true] at e2
      exact ⟨e2, by rw [h1 i, e2]⟩
    · rw [h1 i, (not_mem_support_iff P i).1 hi, letterMul_zero_left]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma phase_eq (P : Pauli n) (c : Pauli n × Pauli n) (H : c.2 = pauliProd P c.1) :
    pauliPhase c.2 c.1 = star (pauliPhase P (restrict (support P) c.1)) := by
  unfold pauliPhase
  rw [star_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [H]
  simp only [pauliProd, restrict]
  by_cases hi : i ∈ support P
  · simp only [hi, if_true]; exact letterPhase_mul _ _
  · rw [(not_mem_support_iff P i).1 hi, letterMul_zero_left, letterPhase_self]
    simp [letterPhase_zero_left]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma star_phase_P (P : Pauli n) : star (pauliPhase P P) = 1 := by
  simp [pauliPhase, letterPhase_self]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma star_phase_0 (P : Pauli n) : star (pauliPhase P 0) = 1 := by
  simp [pauliPhase, letterPhase_zero_right]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma Vmat_apply_ne {k : ℕ} (a b : Idx n k) (ha : a.1.2 ≠ 0) :
    Vmat n k a b = if confuses b.1 a.1 then
      (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0 := by
  unfold Vmat
  simp only [ha, ne_eq, not_false_eq_true, if_true]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma Vmat_apply_eq {k : ℕ} (a b : Idx n k) (ha : a.1.2 = 0) :
    Vmat n k a b =
      (if b.1 = a.1 then 2 else 0) +
      (if support b.1.1 ⊆ support a.1.1 ∧ b.1.1 ≠ 0 ∧ b.1.1 ≠ a.1.1 ∧
          b.1.2 = pauliProd a.1.1 b.1.1 then star (pauliPhase a.1.1 b.1.1) else 0) +
      (if confuses b.1 a.1 ∧ b.1 ≠ a.1 then
        (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0) -
      (if confuses b.1 (0, a.1.1) ∧ b.1 ≠ (0, a.1.1) then
        (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0) := by
  unfold Vmat
  simp only [ha, ne_eq, not_true_eq_false, if_false]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma confuses_ne_zero_1 {Q P : Pauli n × Pauli n} (h : confuses Q P) (hP : P.1 ≠ 0) : Q.1 ≠ 0 := by
  intro hQ
  apply hP
  rw [confuses_iff] at h
  funext i
  by_cases hi : i ∈ pairSupport P
  · rw [← (h.1 i hi).1, hQ]
  · exact ((not_mem_pairSupport_iff P i).1 hi).1
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma confuses_ne_zero_2 {Q P : Pauli n × Pauli n} (h : confuses Q P) (hP : P.2 ≠ 0) : Q.2 ≠ 0 := by
  intro hQ
  apply hP
  rw [confuses_iff] at h
  funext i
  by_cases hi : i ∈ pairSupport P
  · rw [← (h.1 i hi).2, hQ]
  · exact ((not_mem_pairSupport_iff P i).1 hi).2
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma mobius_Idx {k : ℕ} (a c : Idx n k) :
    ∑ b : Idx n k, (if confuses b.1 a.1 ∧ confuses c.1 b.1 then
      ((-1 : ℂ)) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0) =
      if c.1 = a.1 then 1 else 0 := by
  rw [sum_Idx (fun b => if confuses b a.1 ∧ confuses c.1 b then
      ((-1 : ℂ)) ^ ((pairSupport b).card - (pairSupport a.1).card) else 0), mobius]
  intro P hP
  rw [if_neg]
  rintro ⟨h1, h2⟩
  apply hP
  exact ⟨confuses_ne_zero_1 h1 a.2.1, (Finset.card_le_card (confuses_support h2)).trans c.2.2⟩
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
theorem VA_one (k : ℕ) : Vmat n k * Amat n k = 1 := by
  ext a c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hac : (a = c) ↔ (c.1 = a.1) := ⟨fun h => by rw [h], fun h => (Subtype.ext h).symm⟩
  simp_rw [Amat_apply]
  by_cases ha : a.1.2 ≠ 0
  · simp_rw [Vmat_apply_ne a _ ha]
    have hterm : ∀ b : Idx n k, (if confuses b.1 a.1 then
        (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0) *
        ((if confuses c.1 b.1 then 1 else 0) - (1 / 2 : ℂ) * (if b.1.2 = 0 ∧
          pauliProd c.1.2 c.1.1 = b.1.1 then pauliPhase c.1.2 c.1.1 else 0)) =
        if confuses b.1 a.1 ∧ confuses c.1 b.1 then
          (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0 := by
      intro b
      by_cases h1 : confuses b.1 a.1
      · have hb2 : b.1.2 ≠ 0 := confuses_ne_zero_2 h1 ha
        by_cases h2 : confuses c.1 b.1
        · simp [h1, h2, hb2]
        · simp [h1, h2, hb2]
      · simp [h1]
    simp_rw [hterm]
    rw [mobius_Idx]
    simp only [hac]
  · push Not at ha
    simp_rw [Vmat_apply_eq a _ ha]
    set P : Pauli n := a.1.1 with hPdef
    have hP : P ≠ 0 := a.2.1
    have haP : a.1 = (P, 0) := Prod.ext rfl ha
    have hSa : pairSupport a.1 = support P := by rw [haP, pairSupport_P0]
    set w : ℂ := pauliPhase c.1.2 c.1.1 with hw
    set Q0 : Pauli n := restrict (support P) c.1.1 with hQ0
    set H : Prop := c.1.2 = pauliProd P c.1.1 with hH
    set A : Idx n k → ℂ := fun b => (if confuses c.1 b.1 then 1 else 0) - (1 / 2 : ℂ) *
      (if b.1.2 = 0 ∧ pauliProd c.1.2 c.1.1 = b.1.1 then w else 0) with hA
    change ∑ b : Idx n k, (_ + _ + _ - _) * A b = _
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have S1 : ∑ b : Idx n k, (if b.1 = a.1 then (2 : ℂ) else 0) * A b = 2 * A a := by
      have : ∀ b : Idx n k, (if b.1 = a.1 then (2 : ℂ) else 0) * A b =
          if a = b then 2 * A a else 0 := by
        intro b
        by_cases hb : a = b
        · subst hb; simp
        · rw [if_neg hb, if_neg (fun e => hb (Subtype.ext e).symm), zero_mul]
      simp_rw [this]
      rw [Finset.sum_ite_eq]; simp
    have S2 : ∑ b : Idx n k, (if support b.1.1 ⊆ support a.1.1 ∧ b.1.1 ≠ 0 ∧ b.1.1 ≠ a.1.1 ∧
          b.1.2 = pauliProd a.1.1 b.1.1 then star (pauliPhase a.1.1 b.1.1) else 0) * A b =
        if H ∧ Q0 ≠ 0 ∧ Q0 ≠ P then star (pauliPhase P Q0) else 0 := by
      have : ∀ b : Idx n k, (if support b.1.1 ⊆ support a.1.1 ∧ b.1.1 ≠ 0 ∧ b.1.1 ≠ a.1.1 ∧
          b.1.2 = pauliProd a.1.1 b.1.1 then star (pauliPhase a.1.1 b.1.1) else 0) * A b =
          if b.1 = (Q0, pauliProd P Q0) then
            (if H ∧ Q0 ≠ 0 ∧ Q0 ≠ P then star (pauliPhase P Q0) else 0) else 0 := by
        intro b
        by_cases hb : support b.1.1 ⊆ support a.1.1 ∧ b.1.1 ≠ 0 ∧ b.1.1 ≠ a.1.1 ∧
            b.1.2 = pauliProd a.1.1 b.1.1
        · rw [if_pos hb]
          obtain ⟨hs, hne0, hneP, h2⟩ := hb
          have hbeq : b.1 = (b.1.1, pauliProd P b.1.1) := Prod.ext rfl h2
          have hb2 : b.1.2 ≠ 0 := by
            rw [h2]; intro e; rw [pauliProd_eq_zero_iff] at e; exact hneP e.symm
          have hAb : A b = if H ∧ Q0 = b.1.1 then 1 else 0 := by
            simp only [hA, if_neg (fun h : b.1.2 = 0 ∧ _ => hb2 h.1), mul_zero, sub_zero]
            rw [hbeq]
            simp only [confuses_QPQ_iff P b.1.1 hs]
            rfl
          rw [hAb]
          by_cases hq : Q0 = b.1.1
          · have e : b.1 = (Q0, pauliProd P Q0) := by rw [hq]; exact hbeq
            rw [if_pos e]
            by_cases hHH : H
            · rw [if_pos ⟨hHH, hq⟩, if_pos ⟨hHH, hq ▸ hne0, hq ▸ hneP⟩, mul_one, hq]
            · rw [if_neg (fun h => hHH h.1), if_neg (fun h => hHH h.1), mul_zero]
          · rw [if_neg (fun h => hq h.2), mul_zero, if_neg]
            intro e; apply hq; rw [e]
        · rw [if_neg hb, zero_mul]
          by_cases e : b.1 = (Q0, pauliProd P Q0)
          · rw [if_pos e, if_neg]
            rintro ⟨_, h0, hPP⟩
            apply hb
            rw [e]
            exact ⟨restrict_support_sub _ _, h0, hPP, rfl⟩
          · rw [if_neg e]
      simp_rw [this]
      rw [sum_Idx_ite_eq]
      by_cases hc : H ∧ Q0 ≠ 0 ∧ Q0 ≠ P
      · rw [if_pos hc, if_pos]
        refine ⟨hc.2.1, ?_⟩
        rw [pairSupport_QPQ P Q0 (restrict_support_sub _ _), ← hSa]
        exact a.2.2
      · rw [if_neg hc]; simp
    have S3 : ∑ b : Idx n k, (if confuses b.1 a.1 ∧ b.1 ≠ a.1 then
          (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0) * A b =
        (if c.1 = a.1 then 1 else 0) - (if confuses c.1 a.1 then 1 else 0) := by
      have : ∀ b : Idx n k, (if confuses b.1 a.1 ∧ b.1 ≠ a.1 then
          (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0) * A b =
          (if confuses b.1 a.1 ∧ confuses c.1 b.1 then
            (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0) -
          (if a = b then (if confuses c.1 a.1 then 1 else 0) else 0) := by
        intro b
        by_cases hba : a = b
        · subst hba
          simp [confuses_refl]
        · have hne : b.1 ≠ a.1 := fun e => hba (Subtype.ext e).symm
          rw [if_neg hba, sub_zero]
          by_cases h1 : confuses b.1 a.1
          · have hb2 : b.1.2 ≠ 0 := by
              intro hb0
              apply hne
              rw [haP] at h1 ⊢
              rw [confuses_P0_iff] at h1
              have := h1.1
              rw [hb0, eq_comm, pauliProd_eq_zero_iff] at this
              exact Prod.ext this.symm hb0
            simp only [hA, if_pos (And.intro h1 hne), if_neg (fun h : b.1.2 = 0 ∧ _ => hb2 h.1)]
            by_cases h2 : confuses c.1 b.1 <;> simp [h1, h2]
          · simp [h1]
      simp_rw [this]
      rw [Finset.sum_sub_distrib, mobius_Idx, Finset.sum_ite_eq]
      simp
    have S4 : ∑ b : Idx n k, (if confuses b.1 (0, a.1.1) ∧ b.1 ≠ (0, a.1.1) then
          (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0) * A b =
        - (if confuses c.1 (0, P) then 1 else 0) := by
      set F : Pauli n × Pauli n → ℂ := fun Q => if Q.1 ≠ 0 then (if confuses Q (0, P) ∧
          confuses c.1 Q then (-1 : ℂ) ^ ((pairSupport Q).card - (pairSupport a.1).card) else 0)
          else 0 with hF
      have : ∀ b : Idx n k, (if confuses b.1 (0, a.1.1) ∧ b.1 ≠ (0, a.1.1) then
          (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0) * A b = F b.1 := by
        intro b
        change (if confuses b.1 (0, P) ∧ b.1 ≠ (0, P) then
          (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0) * A b = F b.1
        simp only [hF, b.2.1, ne_eq, not_false_eq_true, if_true]
        have hne : b.1 ≠ (0, P) := fun e => b.2.1 (by rw [e])
        by_cases h1 : confuses b.1 (0, P)
        · have hb2 : b.1.2 ≠ 0 := confuses_ne_zero_2 h1 (by simpa using hP)
          rw [if_pos (And.intro h1 hne)]
          simp only [hA, if_neg (fun h : b.1.2 = 0 ∧ _ => hb2 h.1)]
          by_cases h2 : confuses c.1 b.1 <;> simp [h1, h2]
        · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), zero_mul]
      rw [Finset.sum_congr rfl (fun b _ => this b), sum_Idx F]
      · simp only [hF]
        rw [show (∑ Q : Pauli n × Pauli n, if Q.1 ≠ 0 then (if confuses Q (0, P) ∧ confuses c.1 Q then
            (-1 : ℂ) ^ ((pairSupport Q).card - (pairSupport a.1).card) else 0) else 0) =
            (∑ Q : Pauli n × Pauli n, (if confuses Q (0, P) ∧ confuses c.1 Q then
            (-1 : ℂ) ^ ((pairSupport Q).card - (pairSupport (0, P)).card) else 0)) -
            ∑ Q : Pauli n × Pauli n, (if Q = (0, P) then
              (if confuses c.1 (0, P) then 1 else 0) else 0) by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun Q _ => ?_)
          have hcard : (pairSupport (0, P)).card = (pairSupport a.1).card := by
            rw [hSa, pairSupport_0P]
          rw [hcard]
          by_cases hQ : Q = (0, P)
          · subst hQ; rw [hcard, Nat.sub_self, pow_zero]; simp [confuses_refl]
          · rw [if_neg hQ, sub_zero]
            by_cases hQ1 : Q.1 = 0
            · rw [if_neg (not_not.2 hQ1), if_neg]
              rintro ⟨h1, _⟩
              apply hQ
              rw [confuses_iff, pairSupport_0P] at h1
              refine Prod.ext hQ1 ?_
              funext i
              by_cases hi : i ∈ support P
              · exact (h1.1 i hi).2
              · rw [← h1.2 i hi, hQ1]; exact ((not_mem_support_iff P i).1 hi).symm
            · rw [if_pos hQ1]]
        rw [mobius, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true]
        rw [if_neg (fun e => c.2.1 (by rw [e]))]
        ring
      · intro Q hQ
        simp only [hF]
        by_cases hQ1 : Q.1 ≠ 0
        · rw [if_pos hQ1, if_neg]
          rintro ⟨_, h2⟩
          exact hQ ⟨hQ1, (Finset.card_le_card (confuses_support h2)).trans c.2.2⟩
        · rw [if_neg hQ1]
    rw [S1, S2, S3, S4]
    have hca : confuses c.1 a.1 ↔ H ∧ Q0 = P := by rw [haP, confuses_P0_iff]
    have hc0 : confuses c.1 (0, P) ↔ H ∧ Q0 = 0 := by rw [confuses_0P_iff]
    have hG : (a.1.2 = 0 ∧ pauliProd c.1.2 c.1.1 = a.1.1) ↔ H := by
      rw [pauliProd_eq_iff]; exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
    simp only [hA]
    rw [if_congr hca rfl rfl, if_congr hc0 rfl rfl, if_congr hG rfl rfl]
    simp only [hac]
    by_cases hHH : H
    · have hwq : w = star (pauliPhase P Q0) := phase_eq P c.1 hHH
      by_cases hq : Q0 = P
      · have hq0 : Q0 ≠ 0 := by rw [hq]; exact hP
        simp only [hHH, hq, true_and, if_true, ne_eq, not_true_eq_false, and_false, if_false]
        rw [hwq, hq, star_phase_P]
        split_ifs <;> ring
      · by_cases hq0 : Q0 = 0
        · simp only [hHH, hq0, true_and, if_true, ne_eq, not_true_eq_false, and_false, if_false,
            false_and]
          have h0P : ¬ (0 : Pauli n) = P := fun e => hP e.symm
          simp only [h0P, if_false]
          rw [hwq, hq0, star_phase_0]
          split_ifs <;> ring
        · simp only [hHH, hq, hq0, true_and, if_true, ne_eq, not_false_eq_true, and_self,
            if_false]
          rw [hwq]
          split_ifs <;> ring
    · simp only [hHH, false_and, if_false]
      split_ifs <;> ring
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma site_eq {k : ℕ} (y : Idx n k → ℂ) (i : Fin n) :
    ((∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
      ‖ext y P‖₊ : ℝ≥0) : ℝ) = ss y i := by
  rw [NNReal.coe_sum]
  simp only [coe_nnnorm]
  unfold ss
  let g : Pauli n × Pauli n → ℝ := fun P =>
    if h : P.1 ≠ 0 ∧ (pairSupport P).card ≤ k then
      (if i ∈ pairSupport P then ‖y ⟨P, h⟩‖ else 0) else 0
  have hg : ∀ b : Idx n k, (if i ∈ pairSupport b.1 then ‖y b‖ else 0) = g b.1 := by
    intro b; simp only [g, dif_pos b.2]
  simp_rw [hg]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun P : Pauli n × Pauli n =>
    P.1 ≠ 0 ∧ (pairSupport P).card ≤ k)) (by simp) g]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  by_cases h : P.1 ≠ 0 ∧ (pairSupport P).card ≤ k
  · simp only [g, dif_pos h, if_pos h, ext]
    by_cases hi : i ∈ pairSupport P
    · simp [hi, h.1]
    · simp [hi]
  · simp only [g, dif_neg h, if_neg h, ext]
    split_ifs <;> simp
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma b1Norm_ext_eq {k : ℕ} (y : Idx n k → ℂ) : b1Norm (ext y) = (supN y : ℝ) := by
  unfold b1Norm supN
  congr 2
  funext i
  apply NNReal.eq
  rw [site_eq]
  rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ss_le_b1 {k : ℕ} (y : Idx n k → ℂ) (i : Fin n) : ss y i ≤ b1Norm (ext y) := by
  rw [b1Norm_ext_eq]
  have : ssN y i ≤ supN y := Finset.le_sup (f := ssN y) (Finset.mem_univ i)
  exact this
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma b1_le_of_ss {k : ℕ} (y x : Idx n k → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, ss y i ≤ C * ss x i) : b1Norm (ext y) ≤ C * b1Norm (ext x) := by
  rw [b1Norm_ext_eq y]
  have hb : 0 ≤ b1Norm (ext x) := by rw [b1Norm_ext_eq]; exact NNReal.coe_nonneg _
  have : supN y ≤ ⟨C * b1Norm (ext x), mul_nonneg hC hb⟩ := by
    apply Finset.sup_le
    intro i _
    show ss y i ≤ C * b1Norm (ext x)
    exact (h i).trans (mul_le_mul_of_nonneg_left (ss_le_b1 x i) hC)
  exact this
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}

lemma norm_le_b1 {k : ℕ} (y : Idx n k → ℂ) : ‖y‖ ≤ b1Norm (ext y) := by
  have hb : 0 ≤ b1Norm (ext y) := by rw [b1Norm_ext_eq]; exact NNReal.coe_nonneg _
  refine (pi_norm_le_iff_of_nonneg hb).2 (fun b => ?_)
  obtain ⟨i, hi⟩ : ∃ i, i ∈ pairSupport b.1 := by
    by_contra hne
    push Not at hne
    apply b.2.1
    funext j
    exact ((not_mem_pairSupport_iff b.1 j).1 (hne j)).1
  refine le_trans ?_ (ss_le_b1 y i)
  unfold ss
  classical
  have := Finset.single_le_sum (f := fun c : Idx n k => if i ∈ pairSupport c.1 then ‖y c‖ else 0)
    (fun c _ => by split_ifs <;> simp) (Finset.mem_univ b)
  simp only [hi, if_true] at this
  convert this
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma ss_mulVec_le {k : ℕ} (M : Matrix (Idx n k) (Idx n k) ℂ) (C : ℝ)
    (hM : ∀ b : Idx n k, ∀ i : Fin n,
      ∑ a : Idx n k, (if i ∈ pairSupport a.1 then ‖M a b‖ else 0) ≤
        C * (if i ∈ pairSupport b.1 then 1 else 0))
    (x : Idx n k → ℂ) (i : Fin n) : ss (M.mulVec x) i ≤ C * ss x i := by
  unfold ss
  calc ∑ a : Idx n k, (if i ∈ pairSupport a.1 then ‖M.mulVec x a‖ else 0)
      ≤ ∑ a : Idx n k, ∑ b : Idx n k, (if i ∈ pairSupport a.1 then ‖M a b‖ * ‖x b‖ else 0) := by
        apply Finset.sum_le_sum
        intro a _
        split_ifs
        · simp only [Matrix.mulVec, dotProduct]
          refine (norm_sum_le _ _).trans ?_
          apply le_of_eq
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [norm_mul]
        · simp
    _ = ∑ b : Idx n k, ‖x b‖ * ∑ a : Idx n k, (if i ∈ pairSupport a.1 then ‖M a b‖ else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        split_ifs <;> ring
    _ ≤ ∑ b : Idx n k, ‖x b‖ * (C * (if i ∈ pairSupport b.1 then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left (hM b i) (norm_nonneg _)
    _ = C * ∑ b : Idx n k, (if i ∈ pairSupport b.1 then ‖x b‖ else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        split_ifs <;> ring
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma confuses_eq_mid {a b : Pauli n × Pauli n} (h : confuses b a) :
    a = mid (pairSupport a) b := by
  rw [confuses_iff] at h
  ext : 1
  · funext i; simp only [mid]
    by_cases hi : i ∈ pairSupport a
    · simp [hi, (h.1 i hi).1]
    · simp [hi, ((not_mem_pairSupport_iff a i).1 hi).1]
  · funext i; simp only [mid]
    by_cases hi : i ∈ pairSupport a
    · simp [hi, (h.1 i hi).2]
    · simp [hi, ((not_mem_pairSupport_iff a i).1 hi).2]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma count_below {k : ℕ} (b : Idx n k) (i : Fin n) :
    ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ confuses b.1 a.1 then (1 : ℝ) else 0) ≤
      2 ^ k * (if i ∈ pairSupport b.1 then 1 else 0) := by
  rw [Finset.sum_boole]
  by_cases hi : i ∈ pairSupport b.1
  · rw [if_pos hi, mul_one]
    have hcard : (Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        confuses b.1 a.1)).card ≤ (pairSupport b.1).powerset.card := by
      apply Finset.card_le_card_of_injOn (fun a => pairSupport a.1)
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
        simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
        exact confuses_support ha.2
      · intro a ha a' ha' e
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ha'
        apply Subtype.ext
        rw [confuses_eq_mid ha.2, confuses_eq_mid ha'.2]
        simp only at e
        rw [e]
    rw [Finset.card_powerset] at hcard
    have h2 : (2 : ℝ) ^ (pairSupport b.1).card ≤ 2 ^ k :=
      pow_le_pow_right₀ (by norm_num) b.2.2
    calc ((Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        confuses b.1 a.1)).card : ℝ) ≤ ((2 ^ (pairSupport b.1).card : ℕ) : ℝ) := by
          exact_mod_cast hcard
      _ ≤ 2 ^ k := by push_cast; exact h2
  · rw [if_neg hi, mul_zero]
    have : Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        confuses b.1 a.1) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      rintro a - ⟨h1, h2⟩
      exact hi (confuses_support h2 h1)
    rw [this]; simp
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma count_eq {k : ℕ} (b : Idx n k) (i : Fin n) (p : Pauli n × Pauli n)
    (hp : i ∈ pairSupport p → i ∈ pairSupport b.1) :
    ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ a.1 = p then (1 : ℝ) else 0) ≤
      (if i ∈ pairSupport b.1 then 1 else 0) := by
  by_cases hi : i ∈ pairSupport p
  · rw [if_pos (hp hi)]
    calc ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ a.1 = p then (1 : ℝ) else 0)
        ≤ ∑ a : Idx n k, (if a.1 = p then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum; intro a _
          split_ifs with h1 h2 <;> first | exact le_rfl | (exact absurd h1.2 h2) | norm_num
      _ ≤ 1 := by
          rw [Finset.sum_boole]
          have : (Finset.univ.filter (fun a : Idx n k => a.1 = p)).card ≤ 1 := by
            apply Finset.card_le_one.2
            intro a ha a' ha'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
            exact Subtype.ext (ha.trans ha'.symm)
          exact_mod_cast this
  · apply le_trans _ (by split_ifs <;> norm_num : (0 : ℝ) ≤ if i ∈ pairSupport b.1 then 1 else 0)
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hi (h2 ▸ h1)
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma mem_W0 {k : ℕ} (b : Idx n k) (i : Fin n) :
    i ∈ pairSupport (pauliProd b.1.2 b.1.1, (0 : Pauli n)) → i ∈ pairSupport b.1 := by
  rw [pairSupport_P0, mem_support_iff, mem_pairSupport_iff]
  intro h
  by_contra h'
  push Not at h'
  apply h
  simp [pauliProd, h'.1, h'.2, letterMul_self]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma norm_letterPhase (a b : Fin 4) : ‖letterPhase a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma norm_star_pauliPhase (P Q : Pauli n) : ‖star (pauliPhase P Q)‖ = 1 := by
  rw [norm_star, pauliPhase, norm_prod]
  simp [norm_letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma norm_Amat_le {k : ℕ} (a b : Idx n k) :
    ‖Amat n k a b‖ ≤ (if confuses b.1 a.1 then (1 : ℝ) else 0) +
      (1 / 2) * (if a.1 = (pauliProd b.1.2 b.1.1, 0) then 1 else 0) := by
  rw [Amat_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp
  · rw [norm_mul]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    by_cases h : a.1.2 = 0 ∧ pauliProd b.1.2 b.1.1 = a.1.1
    · rw [if_pos h, if_pos (Prod.ext h.2.symm h.1)]
      rw [pauliPhase, norm_prod]; simp [norm_letterPhase]
    · rw [if_neg h]; simp only [norm_zero]; split_ifs <;> norm_num
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma restrict_of_support_sub (S : Finset (Fin n)) (Q : Pauli n) (h : support Q ⊆ S) :
    restrict S Q = Q := by
  funext i
  simp only [restrict]
  split_ifs with hi
  · rfl
  · exact ((not_mem_support_iff Q i).1 (fun hq => hi (h hq))).symm
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma norm_Vmat_le {k : ℕ} (a b : Idx n k) :
    ‖Vmat n k a b‖ ≤ (if confuses b.1 a.1 then (1 : ℝ) else 0) +
      (if a = b then 1 else 0) + (if a.1 = (pauliProd b.1.2 b.1.1, 0) then 1 else 0) := by
  have hnn : ∀ (p : Prop) [Decidable p], (0 : ℝ) ≤ if p then 1 else 0 := by
    intro p _; split_ifs <;> norm_num
  by_cases ha : a.1.2 ≠ 0
  · rw [Vmat_apply_ne a b ha]
    have : ‖(if confuses b.1 a.1 then
        (-1 : ℂ) ^ ((pairSupport b.1).card - (pairSupport a.1).card) else 0)‖ ≤
        (if confuses b.1 a.1 then (1 : ℝ) else 0) := by
      split_ifs <;> simp
    linarith [hnn (a = b), hnn (a.1 = (pauliProd b.1.2 b.1.1, 0))]
  · push Not at ha
    rw [Vmat_apply_eq a b ha]
    set P := a.1.1 with hPdef
    have hP : P ≠ 0 := a.2.1
    have haP : a.1 = (P, 0) := Prod.ext rfl ha
    by_cases hab : a = b
    · subst hab
      have h2 : ¬ (support a.1.1 ⊆ support a.1.1 ∧ a.1.1 ≠ 0 ∧ a.1.1 ≠ a.1.1 ∧
          a.1.2 = pauliProd a.1.1 a.1.1) := fun h => h.2.2.1 rfl
      have h3 : ¬ (confuses a.1 a.1 ∧ a.1 ≠ a.1) := fun h => h.2 rfl
      have h4 : ¬ (confuses a.1 (0, a.1.1) ∧ a.1 ≠ (0, a.1.1)) := by
        rintro ⟨h, _⟩
        rw [confuses_0P_iff] at h
        apply hP
        rw [← h.2, restrict_of_support_sub _ _ le_rfl]
      rw [if_pos rfl, if_neg h2, if_neg h3, if_neg h4, if_pos (confuses_refl _), if_pos rfl]
      norm_num
      linarith [hnn (a.1 = (pauliProd a.1.2 a.1.1, 0))]
    · have hne : b.1 ≠ a.1 := fun e => hab (Subtype.ext e).symm
      rw [if_neg hne, zero_add]
      have hW : ∀ h : b.1.2 = pauliProd P b.1.1,
          (if a.1 = (pauliProd b.1.2 b.1.1, 0) then (1 : ℝ) else 0) = 1 := by
        intro h
        rw [if_pos]
        rw [haP]
        congr 1
        exact ((pauliProd_eq_iff _ _ _).2 h).symm
      by_cases h2 : support b.1.1 ⊆ support a.1.1 ∧ b.1.1 ≠ 0 ∧ b.1.1 ≠ a.1.1 ∧
          b.1.2 = pauliProd a.1.1 b.1.1
      · have h3 : ¬ (confuses b.1 a.1 ∧ b.1 ≠ a.1) := by
          rintro ⟨h, _⟩
          rw [haP, confuses_P0_iff, restrict_of_support_sub _ _ h2.1] at h
          exact h2.2.2.1 h.2
        have h4 : ¬ (confuses b.1 (0, a.1.1) ∧ b.1 ≠ (0, a.1.1)) := by
          rintro ⟨h, _⟩
          rw [confuses_0P_iff, restrict_of_support_sub _ _ h2.1] at h
          exact h2.2.1 h.2
        rw [if_pos h2, if_neg h3, if_neg h4, add_zero, sub_zero, norm_star_pauliPhase,
          hW h2.2.2.2]
        linarith [hnn (confuses b.1 a.1), hnn (a = b)]
      · rw [if_neg h2, zero_add]
        by_cases h3 : confuses b.1 a.1 ∧ b.1 ≠ a.1
        · have h4 : ¬ (confuses b.1 (0, a.1.1) ∧ b.1 ≠ (0, a.1.1)) := by
            rintro ⟨h, _⟩
            have h' := h3.1
            rw [haP, confuses_P0_iff] at h'
            rw [confuses_0P_iff] at h
            exact hP (h'.2.symm.trans h.2)
          have hb := h3.1
          rw [haP, confuses_P0_iff] at hb
          rw [if_pos h3, if_neg h4, sub_zero, hW hb.1, if_pos h3.1]
          simp only [norm_pow, norm_neg, norm_one, one_pow]
          linarith [hnn (a = b)]
        · rw [if_neg h3, zero_sub, norm_neg]
          by_cases h4 : confuses b.1 (0, a.1.1) ∧ b.1 ≠ (0, a.1.1)
          · have hb := h4.1
            rw [confuses_0P_iff] at hb
            rw [if_pos h4, hW hb.1]
            simp only [norm_pow, norm_neg, norm_one, one_pow]
            linarith [hnn (confuses b.1 a.1), hnn (a = b)]
          · rw [if_neg h4, norm_zero]
            linarith [hnn (confuses b.1 a.1), hnn (a.1 = (pauliProd b.1.2 b.1.1, 0)), hnn (a = b)]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma col_bound {k : ℕ} (M : Matrix (Idx n k) (Idx n k) ℂ)
    (hM : ∀ a b : Idx n k, ‖M a b‖ ≤ (if confuses b.1 a.1 then (1 : ℝ) else 0) +
      (if a = b then 1 else 0) + (if a.1 = (pauliProd b.1.2 b.1.1, 0) then 1 else 0))
    (b : Idx n k) (i : Fin n) :
    ∑ a : Idx n k, (if i ∈ pairSupport a.1 then ‖M a b‖ else 0) ≤
      (2 ^ k + 2) * (if i ∈ pairSupport b.1 then 1 else 0) := by
  calc ∑ a : Idx n k, (if i ∈ pairSupport a.1 then ‖M a b‖ else 0)
      ≤ ∑ a : Idx n k, ((if i ∈ pairSupport a.1 ∧ confuses b.1 a.1 then (1 : ℝ) else 0) +
          (if a = b then (if i ∈ pairSupport b.1 then 1 else 0) else 0) +
          (if i ∈ pairSupport a.1 ∧ a.1 = (pauliProd b.1.2 b.1.1, 0) then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases hi : i ∈ pairSupport a.1
        · rw [if_pos hi]
          refine (hM a b).trans (le_of_eq ?_)
          by_cases hab : a = b
          · subst hab; simp [hi]
          · simp [hi, hab]
        · rw [if_neg hi]
          have : ¬ (a = b ∧ i ∈ pairSupport b.1) := fun h => hi (h.1 ▸ h.2)
          apply add_nonneg (add_nonneg (by simp [hi]) ?_) (by simp [hi])
          split_ifs <;> norm_num
    _ = ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ confuses b.1 a.1 then (1 : ℝ) else 0) +
        (if i ∈ pairSupport b.1 then 1 else 0) +
        ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ a.1 = (pauliProd b.1.2 b.1.1, 0) then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
    _ ≤ 2 ^ k * (if i ∈ pairSupport b.1 then 1 else 0) + (if i ∈ pairSupport b.1 then 1 else 0) +
        (if i ∈ pairSupport b.1 then 1 else 0) := by
        gcongr
        · exact count_below b i
        · exact count_eq b i _ (mem_W0 b i)
    _ = (2 ^ k + 2) * (if i ∈ pairSupport b.1 then 1 else 0) := by ring
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma b1_mulVec_le {k : ℕ} (M : Matrix (Idx n k) (Idx n k) ℂ)
    (hM : ∀ a b : Idx n k, ‖M a b‖ ≤ (if confuses b.1 a.1 then (1 : ℝ) else 0) +
      (if a = b then 1 else 0) + (if a.1 = (pauliProd b.1.2 b.1.1, 0) then 1 else 0))
    (x : Idx n k → ℂ) : b1Norm (ext (M.mulVec x)) ≤ 4 ^ k * b1Norm (ext x) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hempty : IsEmpty (Idx n 0) := ⟨fun b => b.2.1 (by
      funext i
      have := b.2.2
      rw [Nat.le_zero, Finset.card_eq_zero] at this
      have hi : i ∉ pairSupport b.1 := by rw [this]; simp
      exact ((not_mem_pairSupport_iff b.1 i).1 hi).1)⟩
    have h0 : ∀ y : Idx n 0 → ℂ, b1Norm (ext y) = 0 := by
      intro y
      rw [b1Norm_ext_eq]
      have : supN y = 0 := by
        unfold supN
        apply le_antisymm _ (zero_le')
        apply Finset.sup_le
        intro i _
        show ss y i ≤ 0
        unfold ss
        simp
      rw [this]; rfl
    rw [h0, h0]; simp
  · have hC : (2 : ℝ) ^ k + 2 ≤ 4 ^ k := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have : (4 : ℝ) ^ (j + 1) = 2 ^ (j + 1) * 2 ^ (j + 1) := by
        rw [← mul_pow]; norm_num
      rw [this, pow_succ]
      nlinarith
    have hb : 0 ≤ b1Norm (ext x) := by rw [b1Norm_ext_eq]; exact NNReal.coe_nonneg _
    refine (b1_le_of_ss _ x (2 ^ k + 2) (by positivity)
      (ss_mulVec_le M _ (col_bound M hM) x)).trans ?_
    exact mul_le_mul_of_nonneg_right hC hb
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
theorem lemma_3_8_aux (n k : ℕ) (x : Idx n k → ℂ) :
    (‖Matrix.mulVec (Amat n k) x‖ ≤ b1Norm (ext (Matrix.mulVec (Amat n k) x)) ∧
      b1Norm (ext (Matrix.mulVec (Amat n k) x)) ≤ 4 ^ k * b1Norm (ext x)) ∧
    (‖Matrix.mulVec (Amat n k)⁻¹ x‖ ≤ b1Norm (ext (Matrix.mulVec (Amat n k)⁻¹ x)) ∧
      b1Norm (ext (Matrix.mulVec (Amat n k)⁻¹ x)) ≤ 4 ^ k * b1Norm (ext x)) := by
  classical
  have hinv : (Amat n k)⁻¹ = Vmat n k := Matrix.inv_eq_left_inv (VA_one k)
  refine ⟨⟨norm_le_b1 _, b1_mulVec_le _ ?_ x⟩, ⟨norm_le_b1 _, ?_⟩⟩
  · intro a b
    refine (norm_Amat_le a b).trans ?_
    have h1 : (0 : ℝ) ≤ if a = b then 1 else 0 := by split_ifs <;> norm_num
    have h2 : (1 / 2 : ℝ) * (if a.1 = (pauliProd b.1.2 b.1.1, 0) then 1 else 0) ≤
        (if a.1 = (pauliProd b.1.2 b.1.1, 0) then 1 else 0) := by split_ifs <;> norm_num
    linarith
  · rw [hinv]
    exact b1_mulVec_le _ norm_Vmat_le x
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
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma card_paulisOn (S : Finset (Fin n)) : (paulisOn S).card = 4 ^ S.card := by
  rw [paulisOn_eq_piFinset, Fintype.card_piFinset]
  have : ∀ i, ((if i ∈ S then (Finset.univ : Finset (Fin 4)) else {0}) : Finset (Fin 4)).card =
      if i ∈ S then 4 else 1 := by
    intro i; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma norm_pauliPhase (P Q : Pauli n) : ‖pauliPhase P Q‖ = 1 := by
  rw [pauliPhase, norm_prod]; simp [norm_letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma sum_append {M : Type*} [AddCommMonoid M] (a b : ℕ) (F : (Fin (a + b) → Fin 2) → M) :
    ∑ c : Fin (a + b) → Fin 2, F c = ∑ c1 : Fin a → Fin 2, ∑ c2 : Fin b → Fin 2, F (Fin.append c1 c2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) (fun p => F (Fin.append p.1 p.2)) F (fun p => rfl)).symm
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
lemma applySuper_leftRight (a b y : Op (Qubits n)) : applySuper (leftRight a b) y = a * y * b := by
  funext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)); ring
end LindbladStructLearn.CPT
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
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
lemma pauliAvg_sub (S : Finset (Fin n)) (f g : Pauli n → ℂ) :
    pauliAvg S (fun R => f R - g R) = pauliAvg S f - pauliAvg S g := by
  unfold pauliAvg; rw [Finset.sum_sub_distrib, sub_div]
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
lemma WordRep.sum {j : ℕ} {κ : Type*} (s : Finset κ) (F : κ → Finset ι → ℂ)
    (h : ∀ a ∈ s, WordRep j (F a)) : WordRep j (fun Y => ∑ a ∈ s, F a Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WordRep.zero (ι := ι) j
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have := h1.add h2
    simpa [Finset.sum_insert ha] using this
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma recOf_mem (rA : ℤ) (S : List ℤ) (f : ℤ) (hf : f ∈ insert (0 : ℤ) S.toFinset) : recOf rA f ∈ rA :: S := by
  unfold recOf
  split_ifs with h
  · exact List.mem_cons_self
  · rcases Finset.mem_insert.1 hf with h' | h'
    · exact absurd h' h
    · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 h')
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma sitesL_length (im : ℤ → ℤ) (q : ℤ) : (sitesL im q).length = (im q).toNat := by
  simp [sitesL]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma siteEnt_length (im : ℤ → ℤ) (SC SB x : ℤ) : (siteEnt im SC SB x).length = (im (SC + x)).toNat := by
  simp [siteEnt]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma deg_adjZ {n : ℕ} (im : ℤ → ℤ) (k d : ℕ) (rA SC SB : ℤ) (S : List ℤ) (hS0 : ∀ q ∈ S, 0 < q)
    (hrecK : ∀ q ∈ rA :: S, 0 ≤ im q ∧ im q ≤ k)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ sitesL im q, 0 ≤ x ∧ x < n)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ siteEnt im SC SB x ↔ t ∈ S ∧ x ∈ sitesL im t)
    (hcnt : ∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ im (SC + x) ∧ im (SC + x) ≤ d) :
    ∀ i ∈ insert (0 : ℤ) S.toFinset,
      (((insert (0 : ℤ) S.toFinset).filter (adjZ im rA i)).erase i).card ≤ k * d + 1 := by
  intro i hi
  have hri := recOf_mem rA S i hi
  set Ls := (sitesL im (recOf rA i)).flatMap (siteEnt im SC SB) with hLs
  have hsub : (((insert (0 : ℤ) S.toFinset).filter (adjZ im rA i)).erase i) ⊆ insert 0 Ls.toFinset := by
    intro j hj
    obtain ⟨_, hj⟩ := Finset.mem_erase.1 hj
    obtain ⟨hjT, s, hs1, hs2⟩ := Finset.mem_filter.1 hj
    rcases Finset.mem_insert.1 hjT with rfl | hjS
    · exact Finset.mem_insert_self _ _
    · have hjS' := List.mem_toFinset.1 hjS
      have hj0 : j ≠ 0 := (hS0 j hjS').ne'
      rw [recOf, if_neg hj0] at hs2
      obtain ⟨h0, hn⟩ := hsite _ hri s hs1
      exact Finset.mem_insert_of_mem
        (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨s, hs1, (hidx s h0 hn j).2 ⟨hjS', hs2⟩⟩))
  have hlen : Ls.length ≤ k * d := by
    rw [hLs, List.length_flatMap]
    have h1 : ∀ x ∈ (sitesL im (recOf rA i)).map (fun x => (siteEnt im SC SB x).length), x ≤ d := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h0, hn⟩ := hsite _ hri s hs
      rw [siteEnt_length]
      have := hcnt s h0 hn
      omega
    have h2 := List.sum_le_card_nsmul _ d h1
    rw [List.length_map, sitesL_length, smul_eq_mul] at h2
    have h3 : (im (recOf rA i)).toNat ≤ k := by have := hrecK _ hri; omega
    calc _ ≤ (im (recOf rA i)).toNat * d := h2
      _ ≤ k * d := Nat.mul_le_mul_right _ h3
  calc _ ≤ (insert 0 Ls.toFinset).card := Finset.card_le_card hsub
    _ ≤ Ls.toFinset.card + 1 := Finset.card_insert_le _ _
    _ ≤ Ls.length + 1 := by have := List.toFinset_card_le Ls; omega
    _ ≤ k * d + 1 := by omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.recK (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) :
    ∀ q ∈ rA :: S, 0 ≤ s0.intMem q ∧ s0.intMem q ≤ k := fun q hq => by
  obtain ⟨⟨h1, h2, -, -⟩, -⟩ := H.hrec q hq; exact ⟨h1, h2⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.deg (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) :
    ∀ i ∈ insert (0 : ℤ) S.toFinset,
      (((insert (0 : ℤ) S.toFinset).filter (adjZ s0.intMem rA i)).erase i).card ≤ k * d + 1 :=
  deg_adjZ (n := n) s0.intMem k d rA SC SB S H.hS0 H.recK H.hsite H.hidx H.hcnt
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
lemma exp_sub_one_le (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : Real.exp ρ - 1 ≤ ρ + ρ ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := ρ) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 this).2
  linarith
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
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_empty (E : Finset α → ℂ) : urs E ∅ = 0 := by
  rw [urs, dif_neg (by simp)]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_unfold (E : Finset α → ℂ) (S : Finset α) (hS : S.Nonempty) :
    urs E S = E S - ∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V), urs E V * E (S \ V) := by
  rw [urs, dif_pos hS]
  congr 1
  exact Finset.sum_attach _ (fun V => urs E V * E (S \ V))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_rec (E : Finset α → ℂ) (h0 : E ∅ = 1) (S : Finset α) (hS : S.Nonempty) :
    E S = ∑ V ∈ S.powerset.filter (fun V => S.min' hS ∈ V), urs E V * E (S \ V) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun V => V = S)]
  have e1 : (S.powerset.filter (fun V => S.min' hS ∈ V)).filter (fun V => V = S) = {S} := by
    ext V
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; rw [h]; exact ⟨⟨subset_rfl, Finset.min'_mem S hS⟩, rfl⟩
  have e2 : (S.powerset.filter (fun V => S.min' hS ∈ V)).filter (fun V => ¬ V = S) =
      S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun V _ => ?_
    exact and_comm
  rw [e1, e2, Finset.sum_singleton, sdiff_self, Finset.bot_eq_empty, h0, mul_one,
    urs_unfold E S hS]
  ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_congr (E E' : Finset α → ℂ) (S : Finset α) (h : ∀ U ⊆ S, E U = E' U) :
    urs E S = urs E' S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · rw [urs_unfold E S hS, urs_unfold E' S hS, h S subset_rfl]
      congr 1
      refine Finset.sum_congr rfl fun V hV => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hV
      have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
      rw [ih V hss (fun U hU => h U (hU.trans hV.1)), h (S \ V) Finset.sdiff_subset]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS; rw [urs_empty, urs_empty]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_of_vanish (E : Finset α → ℂ) (S : Finset α) (h : ∀ U ⊆ S, U.Nonempty → E U = 0) :
    urs E S = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · rw [urs_unfold E S hS, h S subset_rfl hS, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun V hV => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hV
      have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
      rw [ih V hss (fun U hU hne => h U (hU.trans hV.1) hne), zero_mul]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS; exact urs_empty E
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_sub_self (E : Finset α → ℂ) (S : Finset α) (hS : S.Nonempty)
    (h : ∀ U ⊆ S, U.Nonempty → U ≠ S → E U = 0) : urs E S = E S := by
  rw [urs_unfold E S hS, sub_eq_self]
  refine Finset.sum_eq_zero fun V hV => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hV
  have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
  rw [urs_of_vanish E V (fun U hU hne => h U (hU.trans hV.1) hne
    (fun hUS => (hss.trans_le' (hUS ▸ hU)).ne rfl)), zero_mul]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_split_step (E : Finset α → ℂ) (h0 : E ∅ = 1) (S X U : Finset α) (hUS : U ⊆ S)
    (hmul : ∀ U' ⊆ S, E U' = E (U' ∩ X) * E (U' \ X))
    (hU1 : (U ∩ X).Nonempty) (hU2 : (U \ X).Nonempty) (hU : U.Nonempty) (hr : U.min' hU ∈ X)
    (IH : ∀ V ⊂ U, (V ∩ X).Nonempty → (V \ X).Nonempty → urs E V = 0) : urs E U = 0 := by
  set r := U.min' hU with hrdef
  have hrU : r ∈ U := U.min'_mem hU
  have hUX : ¬ U ⊆ X := by
    obtain ⟨x, hx⟩ := hU2
    rw [Finset.mem_sdiff] at hx
    exact fun h => hx.2 (h hx.1)
  have key := urs_rec E h0 U hU
  have hterm : ∀ V ∈ U.powerset.filter (fun V => r ∈ V), urs E V * E (U \ V) =
      (if V = U then urs E U else 0) +
        (if V ⊆ X then urs E V * E ((U ∩ X) \ V) * E (U \ X) else 0) := by
    intro V hV
    simp only [Finset.mem_filter, Finset.mem_powerset] at hV
    by_cases hVU : V = U
    · subst hVU
      rw [if_pos rfl, if_neg hUX, sdiff_self, Finset.bot_eq_empty, h0]; ring
    · rw [if_neg hVU, zero_add]
      by_cases hVX : V ⊆ X
      · rw [if_pos hVX, hmul (U \ V) (Finset.sdiff_subset.trans hUS)]
        have s1 : (U \ V) ∩ X = (U ∩ X) \ V := by
          ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
        have s2 : (U \ V) \ X = U \ X := by
          ext x; simp only [Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun h => h3 (hVX h)⟩, h3⟩
        rw [s1, s2]; ring
      · rw [if_neg hVX]
        have hss : V ⊂ U := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hVU⟩
        have h1 : (V ∩ X).Nonempty := ⟨r, Finset.mem_inter.2 ⟨hV.2, hr⟩⟩
        have h2 : (V \ X).Nonempty := by
          rw [Finset.not_subset] at hVX
          obtain ⟨x, hx, hxX⟩ := hVX
          exact ⟨x, Finset.mem_sdiff.2 ⟨hx, hxX⟩⟩
        rw [IH V hss h1 h2, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_ite_eq' _ U (fun _ => urs E U), if_pos (by simp [hrU]), ← Finset.sum_filter] at key
  have hfil : (U.powerset.filter (fun V => r ∈ V)).filter (fun V => V ⊆ X) =
      (U ∩ X).powerset.filter (fun V => (U ∩ X).min' hU1 ∈ V) := by
    have hm : (U ∩ X).min' hU1 = r := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_inter.2 ⟨hrU, hr⟩)
      · exact Finset.min'_le _ _ (Finset.mem_inter.1 ((U ∩ X).min'_mem hU1)).1
    rw [hm, Finset.filter_filter]
    ext V
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    tauto
  rw [hfil, ← Finset.sum_mul, ← urs_rec E h0 (U ∩ X) hU1, ← hmul U hUS] at key
  linear_combination -key
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
theorem urs_split (E : Finset α → ℂ) (h0 : E ∅ = 1) (S W : Finset α)
    (hmul : ∀ U ⊆ S, E U = E (U ∩ W) * E (U \ W))
    (h1 : (S ∩ W).Nonempty) (h2 : (S \ W).Nonempty) : urs E S = 0 := by
  suffices H : ∀ U, U ⊆ S → (U ∩ W).Nonempty → (U \ W).Nonempty → urs E U = 0 from
    H S subset_rfl h1 h2
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hUS hU1 hU2
    have hU : U.Nonempty := hU1.mono Finset.inter_subset_left
    by_cases hr : U.min' hU ∈ W
    · exact urs_split_step E h0 S W U hUS hmul hU1 hU2 hU hr
        (fun V hV a b => ih V hV (hV.subset.trans hUS) a b)
    · have hA : ∀ U' ⊆ S, U' ∩ (S \ W) = U' \ W := by
        intro U' hU'; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, -, c⟩; exact ⟨a, c⟩
        · rintro ⟨a, c⟩; exact ⟨a, hU' a, c⟩
      have hB : ∀ U' ⊆ S, U' \ (S \ W) = U' ∩ W := by
        intro U' hU'; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, c⟩; exact ⟨a, by by_contra hw; exact c ⟨hU' a, hw⟩⟩
        · rintro ⟨a, c⟩; exact ⟨a, fun h => h.2 c⟩
      refine urs_split_step E h0 S (S \ W) U hUS ?_ ?_ ?_ hU ?_ ?_
      · intro U' hU'; rw [hA U' hU', hB U' hU', mul_comm]; exact hmul U' hU'
      · rw [hA U hUS]; exact hU2
      · rw [hB U hUS]; exact hU1
      · exact Finset.mem_sdiff.2 ⟨hUS (U.min'_mem hU), hr⟩
      · intro V hV a b
        have hVS : V ⊆ S := hV.subset.trans hUS
        rw [hA V hVS] at a; rw [hB V hVS] at b
        exact ih V hV hVS b a
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
variable (s)
lemma anch_of_unsplit (X : Finset (Fin n)) (C : Finset ι)
    (hsplit : ∀ A ⊆ C, A.Nonempty → (C \ A).Nonempty → ∃ b ∈ A, ∃ c ∈ C \ A, ¬ Disjoint (s b) (s c))
    (htouch : ∃ b ∈ C, ¬ Disjoint (s b) X) : Anch s X C := by
  set A := C.filter (Rch s X C) with hA
  by_contra hcon
  have hne : (C \ A).Nonempty := by
    unfold Anch at hcon
    push Not at hcon
    obtain ⟨b, hb, hnb⟩ := hcon
    exact ⟨b, Finset.mem_sdiff.2 ⟨hb, fun h => hnb (Finset.mem_filter.1 h).2⟩⟩
  obtain ⟨b0, hb0, hb0X⟩ := htouch
  have hAne : A.Nonempty := ⟨b0, Finset.mem_filter.2 ⟨hb0, Rch.base hb0 hb0X⟩⟩
  obtain ⟨b, hb, c, hc, hd⟩ := hsplit A (Finset.filter_subset _ _) hAne hne
  rw [Finset.mem_sdiff] at hc
  exact hc.2 (Finset.mem_filter.2 ⟨hc.1, Rch.step (Finset.mem_filter.1 hb).2 hc.1 hd⟩)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma applySuper_one (X : Op (Qubits n)) : applySuper (1 : Super (Qubits n) (Qubits n)) X = X := by
  ext i j
  simp only [applySuper, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · simp
  · intro r _ hr; simp [Ne.symm hr]
  · simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_empty (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) :
    Ef T t y ∅ Q = if Q.1 = 0 ∧ Q.2 = 0 then 1 else 0 := by
  unfold Ef Lsum
  rw [Finset.sum_empty, smul_zero, NormedSpace.exp_zero]
  unfold locFourier
  have e : ∀ R : Pauli n, applySuper (1 : Super (Qubits n) (Qubits n)) (pauliMatrix R) =
      chi 0 0 (pauliMatrix R) := by
    intro R; rw [applySuper_one]; simp [chi, pauliMatrix_zero]
  simp_rw [e]
  rw [lemma_2_8_aux Q.1 Q.2 0 0 (pairSupport Q) (by simp)]
  have hr : ∀ S : Finset (Fin n), restrict S (0 : Pauli n) = 0 := by
    intro S; funext i; simp [restrict]
  simp only [hr, true_and, and_true]
  by_cases h1 : Q.1 = 0 <;> by_cases h2 : Q.2 = 0 <;> simp [h1, h2, eq_comm]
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
lemma rpair_ne_zero {U : Finset (Fin n)} {Q : Pauli n × Pauli n} {s : Fin n} (hs : s ∈ pairSupport Q)
    (hU : s ∈ U) : ¬ ((rpair U Q).1 = 0 ∧ (rpair U Q).2 = 0) := by
  rintro ⟨h1, h2⟩
  rcases Finset.mem_union.1 hs with h | h
  · have := congrFun h1 s; simp only [rpair, restrict, if_pos hU, Pi.zero_apply] at this
    simp [support, this] at h
  · have := congrFun h2 s; simp only [rpair, restrict, if_pos hU, Pi.zero_apply] at this
    simp [support, this] at h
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
lemma Ef_empty_rpair (t : ℝ) (y : ι → ℂ) (U : Finset (Fin n)) (Q : Pauli n × Pauli n) :
    Ef T t y ∅ (rpair U Q) = if Disjoint U (pairSupport Q) then 1 else 0 := by
  rw [Ef_empty]
  by_cases h : Disjoint U (pairSupport Q)
  · rw [if_pos h, rpair_eq_zero h, if_pos ⟨rfl, rfl⟩]
  · rw [if_neg h, if_neg]
    obtain ⟨s, hsU, hsQ⟩ := Finset.not_disjoint_iff.1 h
    exact rpair_ne_zero hsQ hsU
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Kf_empty (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) : Kf T t y ∅ Q = 0 := by
  unfold Kf
  apply urs_of_vanish
  intro U hU hne
  rw [Ef_empty_rpair, if_neg]
  obtain ⟨s, hs⟩ := hne
  exact Finset.not_disjoint_iff.2 ⟨s, hs, hU hs⟩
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Kf_untouched (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) (s : Fin n)
    (hs : s ∈ pairSupport Q) (hsY : s ∉ tsupp T Y) : Kf T t y Y Q = 0 := by
  unfold Kf
  set V : Finset (Fin n) := Finset.univ \ {s} with hV
  have hA : ∀ a ∈ Y, pairSupport (T a) ⊆ V := by
    intro a ha i hi
    simp only [hV, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    rintro rfl; exact hsY (sub_tsupp T ha hi)
  have hE : ∀ U : Finset (Fin n), Ef T t y Y (rpair U Q) =
      Ef T t y Y (rpair (U \ {s}) Q) * (if s ∈ U then 0 else 1) := by
    intro U
    have h := Ef_split_rpair T t y Y ∅ (Finset.disjoint_empty_right _) V hA (by simp) U Q
    rw [Finset.union_empty] at h
    rw [h]
    have e1 : U ∩ V = U \ {s} := by ext i; simp [hV, Finset.mem_sdiff]
    have e2 : U \ V = U ∩ {s} := by ext i; simp [hV, Finset.mem_sdiff, Finset.mem_inter]
    rw [e1, e2, Ef_empty_rpair]
    congr 1
    by_cases hsU : s ∈ U
    · rw [if_pos hsU, if_neg]
      rw [Finset.not_disjoint_iff]; exact ⟨s, by simp [hsU], hs⟩
    · rw [if_neg hsU, if_pos]
      rw [Finset.disjoint_left]; intro i hi; simp only [Finset.mem_inter, Finset.mem_singleton] at hi
      exact absurd (hi.2 ▸ hi.1) hsU
  by_cases hS : (pairSupport Q \ {s}).Nonempty
  · apply urs_split _ (by rw [rpair_eq_zero (Finset.disjoint_empty_left _)]; exact Ef_triv T t y Y)
      (pairSupport Q) {s}
    · intro U _
      have h1 := hE U
      have h2 := hE (U ∩ {s})
      have e3 : (U ∩ {s}) \ {s} = (∅ : Finset (Fin n)) := by ext i; simp
      rw [e3, rpair_eq_zero (Finset.disjoint_empty_left _), Ef_triv, one_mul] at h2
      rw [h1, h2]
      by_cases hsU : s ∈ U
      · simp [hsU]
      · simp [hsU, mul_comm]
    · exact ⟨s, by simp [hs]⟩
    · exact hS
  · have hSs : pairSupport Q = {s} := by
      apply Finset.eq_singleton_iff_unique_mem.2 ⟨hs, fun x hx => ?_⟩
      by_contra hxs; exact hS ⟨x, by simp [hx, hxs]⟩
    rw [hSs, urs_sub_self _ _ ⟨s, Finset.mem_singleton_self s⟩]
    · rw [hE, if_pos (Finset.mem_singleton_self s), mul_zero]
    · intro U hU hne hUs
      rcases Finset.subset_singleton_iff.1 hU with h | h
      · exact absurd h hne.ne_empty
      · exact absurd h hUs
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
theorem Wt_Kf_cover (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) (C : Finset ι) (s : Fin n)
    (hs : s ∈ pairSupport Q) (hsC : s ∉ tsupp T C) : Wt (fun Y => Kf T t y Y Q) C = 0 := by
  unfold Wt
  apply Finset.sum_eq_zero
  intro Y hY
  show (-1 : ℂ) ^ (C \ Y).card * Kf T t y Y Q = 0
  rw [Kf_untouched T t y Y Q s hs (fun h => hsC ?_), mul_zero]
  obtain ⟨b, hb, hsb⟩ := Finset.mem_biUnion.1 h
  exact Finset.mem_biUnion.2 ⟨b, Finset.mem_powerset.1 hY hb, hsb⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma uc_ge_one : ∀ m : ℕ, 1 ≤ uc m
  | 0 => by simp [uc]
  | m + 1 => by have := uc_ge_one m; simp only [uc]; linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma uD_nonneg : ∀ m : ℕ, 0 ≤ uD m
  | 0 => by simp [uD]
  | m + 1 => by have := uD_nonneg m; simp only [uD]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
lemma uB_nonneg : ∀ m : ℕ, 0 ≤ uB m
  | 0 => le_rfl
  | m + 1 => by
    have := uB_nonneg m
    simp only [uB]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma b1_nonneg' (y : Idx n k → ℂ) : 0 ≤ b1Norm (ext y) := by
  rw [b1Norm_ext_eq]; exact NNReal.coe_nonneg _
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma b1_le_const (y : Idx n k → ℂ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ss y i ≤ C) :
    b1Norm (ext y) ≤ C := by
  rw [b1Norm_ext_eq y]
  have : supN y ≤ ⟨C, hC⟩ := by
    apply Finset.sup_le
    intro i _
    show ss y i ≤ C
    exact h i
  exact this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
open Classical in
lemma ss_le_of (y : Idx n k → ℂ) (f : Idx n k → ℝ) (i : Fin n)
    (h : ∀ b, i ∈ pairSupport b.1 → ‖y b‖ ≤ f b) :
    ss y i ≤ ∑ b : Idx n k, if i ∈ pairSupport b.1 then f b else 0 := by
  unfold ss
  apply Finset.sum_le_sum
  intro b _
  split_ifs with hb
  · exact h b hb
  · exact le_rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
open Classical in
lemma ss_eq_sum (y : Idx n k → ℂ) (i : Fin n) :
    ss y i = ∑ b : Idx n k, if i ∈ pairSupport b.1 then ‖y b‖ else 0 := rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma ss_add_le (y z : Idx n k → ℂ) (i : Fin n) : ss (y + z) i ≤ ss y i + ss z i := by
  classical
  refine (ss_le_of _ (fun b => ‖y b‖ + ‖z b‖) i (fun b _ => norm_add_le _ _)).trans (le_of_eq ?_)
  rw [ss_eq_sum, ss_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma b1_add_le (y z : Idx n k → ℂ) : b1Norm (ext (y + z)) ≤ b1Norm (ext y) + b1Norm (ext z) :=
  b1_le_const _ _ (add_nonneg (b1_nonneg' _) (b1_nonneg' _)) fun i =>
    (ss_add_le y z i).trans (add_le_add (ss_le_b1 y i) (ss_le_b1 z i))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma b1_neg (z : Idx n k → ℂ) : b1Norm (ext (-z)) = b1Norm (ext z) := by
  have : ∀ i, ss (-z) i = ss z i := fun i => by
    rw [ss_eq_sum, ss_eq_sum]; simp
  rw [b1Norm_ext_eq, b1Norm_ext_eq]
  congr 1
  unfold supN
  congr 1
  funext i
  apply Subtype.ext
  exact this i
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma b1_A_le (z : Idx n k → ℂ) :
    b1Norm (ext (Matrix.mulVec (Amat n k) z)) ≤ 4 ^ k * b1Norm (ext z) :=
  (lemma_3_8_aux n k z).1.2
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma b1_Ainv_le (z : Idx n k → ℂ) :
    b1Norm (ext (Matrix.mulVec (Amat n k)⁻¹ z)) ≤ 4 ^ k * b1Norm (ext z) :=
  (lemma_3_8_aux n k z).2.2
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Ainv_A (z : Idx n k → ℂ) :
    Matrix.mulVec (Amat n k)⁻¹ (Matrix.mulVec (Amat n k) z) = z := by
  have hinv : (Amat n k)⁻¹ = Vmat n k := Matrix.inv_eq_left_inv (VA_one k)
  rw [Matrix.mulVec_mulVec, hinv, VA_one, Matrix.one_mulVec]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Amat_ne_imp (a b : Idx n k) (h : Amat n k a b ≠ 0) :
    confuses b.1 a.1 ∨ a.1 = (pauliProd b.1.2 b.1.1, 0) := by
  by_contra hc
  push Not at hc
  apply h
  have := norm_Amat_le a b
  rw [if_neg hc.1, if_neg hc.2] at this
  simpa using this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
open Classical in
lemma card_Acol_le (b : Idx n k) (i : Fin n) :
    (Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧ Amat n k a b ≠ 0)).card ≤
      2 ^ k + 1 := by
  have h1 := count_below b i
  have h2 := count_eq b i _ (mem_W0 b i)
  rw [Finset.sum_boole] at h1 h2
  have hsub : Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧ Amat n k a b ≠ 0) ⊆
      Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧ confuses b.1 a.1) ∪
      Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        a.1 = (pauliProd b.1.2 b.1.1, 0)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
    rcases Amat_ne_imp a b ha.2 with h | h
    · exact Or.inl ⟨ha.1, h⟩
    · exact Or.inr ⟨ha.1, h⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have e1 : ((Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧ confuses b.1 a.1)).card : ℝ)
      ≤ 2 ^ k := by
    refine h1.trans ?_
    split_ifs <;> simp
  have e2 : ((Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        a.1 = (pauliProd b.1.2 b.1.1, 0))).card : ℝ) ≤ 1 := by
    refine h2.trans ?_
    split_ifs <;> simp
  have : ((Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧ Amat n k a b ≠ 0)).card : ℝ)
      ≤ 2 ^ k + 1 := by
    have := (Nat.cast_le (α := ℝ)).2 hc
    push_cast at this
    linarith
  exact_mod_cast this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Amat_supp (a b : Idx n k) (h : Amat n k a b ≠ 0) (i : Fin n) (hi : i ∈ pairSupport a.1) :
    i ∈ pairSupport b.1 := by
  rcases Amat_ne_imp a b h with h | h
  · exact confuses_support h hi
  · exact mem_W0 b i (h ▸ hi)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
open Classical in
lemma cnt_A_le (z : Idx n k → ℂ) (i : Fin n) :
    cnt (Matrix.mulVec (Amat n k) z) i ≤ 2 * 4 ^ k * cnt z i := by
  unfold cnt
  have hsub : Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
      Matrix.mulVec (Amat n k) z a ≠ 0) ⊆
      (Finset.univ.filter (fun b : Idx n k => i ∈ pairSupport b.1 ∧ z b ≠ 0)).biUnion
        (fun b => Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧ Amat n k a b ≠ 0)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha.2
    have hA : Amat n k a b ≠ 0 := left_ne_zero_of_mul hb
    have hz : z b ≠ 0 := right_ne_zero_of_mul hb
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b, ⟨Amat_supp a b hA i ha.1, hz⟩, ha.1, hA⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine (Finset.sum_le_sum fun b _ => card_Acol_le b i).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  apply Nat.mul_le_mul_right
  have h4 : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [h4]; nlinarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma norm_entry_le (v : Idx n k → ℂ) (b : Idx n k) : ‖v b‖ ≤ ‖v‖ := norm_le_pi_norm v b
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma step_entry (L Lb Ls x Fx Fh : Idx n k → ℂ) (hL : L = Lb + Ls) (τ η : ℝ) (hητ : η ≤ τ)
    (hFh : ‖Fx - Fh‖ ≤ η) (b : Idx n k) :
    ‖(Matrix.mulVec (Amat n k) (x - L) - roundVec τ Fh) b‖ ≤
      ‖(Fx - Matrix.mulVec (Amat n k) (x - L)) b‖ + (if τ < ‖Fh b‖ then η else 0) +
        (if Matrix.mulVec (Amat n k) x b ≠ 0 ∨ Matrix.mulVec (Amat n k) Lb b ≠ 0 then 2 * τ else 0) +
        ‖Matrix.mulVec (Amat n k) Ls b‖ := by
  set A := Amat n k
  set R := Fx - Matrix.mulVec A (x - L)
  have hη' : ‖Fh b - Fx b‖ ≤ η := by
    have := norm_entry_le (Fx - Fh) b
    rw [Pi.sub_apply, norm_sub_rev] at this
    exact this.trans hFh
  have hAD : Matrix.mulVec A (x - L) b = Fx b - R b := by simp [R]
  have hnn : ∀ (q : Prop) [Decidable q] (c : ℝ), 0 ≤ c → 0 ≤ if q then c else 0 := by
    intro q _ c hc; split_ifs <;> linarith
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη'
  simp only [roundVec, Pi.sub_apply]
  by_cases hr : ‖Fh b‖ ≤ τ
  · rw [if_pos hr, sub_zero, if_neg (not_lt.2 hr)]
    by_cases hV : Matrix.mulVec A x b ≠ 0 ∨ Matrix.mulVec A Lb b ≠ 0
    · rw [if_pos hV, hAD]
      have : ‖Fx b - R b‖ ≤ ‖Fh b‖ + ‖Fh b - Fx b‖ + ‖R b‖ := by
        have e : Fx b - R b = Fh b - (Fh b - Fx b) - R b := by ring
        rw [e]
        have h1 := norm_sub_le (Fh b - (Fh b - Fx b)) (R b)
        have h2 := norm_sub_le (Fh b) (Fh b - Fx b)
        linarith
      have h4 := norm_nonneg (Matrix.mulVec A Ls b)
      simp only [R] at this ⊢
      linarith
    · push Not at hV
      rw [if_neg (by push Not; exact hV)]
      have e : Matrix.mulVec A (x - L) b = - Matrix.mulVec A Ls b := by
        rw [Matrix.mulVec_sub, hL, Matrix.mulVec_add]
        simp only [Pi.sub_apply, Pi.add_apply, hV.1, hV.2]; ring
      rw [e, norm_neg]
      have := norm_nonneg (R b)
      simp only [R] at this ⊢
      linarith
  · push Not at hr
    rw [if_neg (not_le.2 hr), if_pos hr, hAD]
    have e : Fx b - R b - Fh b = -(R b) - (Fh b - Fx b) := by ring
    rw [e]
    have := (norm_sub_le (-(R b)) (Fh b - Fx b))
    rw [norm_neg] at this
    have h3 := hnn (Matrix.mulVec A x b ≠ 0 ∨ Matrix.mulVec A Lb b ≠ 0) (2 * τ) (by linarith)
    have h4 := norm_nonneg (Matrix.mulVec A Ls b)
    simp only [R] at this ⊢
    linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma sS_mono {f g : Idx n k → ℝ} {i : Fin n} (h : ∀ b, i ∈ pairSupport b.1 → f b ≤ g b) :
    sS f i ≤ sS g i := by
  unfold sS; apply Finset.sum_le_sum; intro b _; split_ifs with hb
  · exact h b hb
  · exact le_rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma sS_add (f g : Idx n k → ℝ) (i : Fin n) : sS (fun b => f b + g b) i = sS f i + sS g i := by
  unfold sS; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma sS_mul (c : ℝ) (f : Idx n k → ℝ) (i : Fin n) : sS (fun b => c * f b) i = c * sS f i := by
  unfold sS; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma ss_eq_sS (y : Idx n k → ℂ) (i : Fin n) : ss y i = sS (fun b => ‖y b‖) i := rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma cnt_eq_sS (z : Idx n k → ℂ) (i : Fin n) :
    (cnt z i : ℝ) = sS (fun b => if z b ≠ 0 then 1 else 0) i := by
  unfold cnt sS
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : i ∈ pairSupport b.1 <;> by_cases h2 : z b = 0 <;> simp [h1, h2]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma stage1_entry (L Lb Ls x Fx Fh : Idx n k → ℂ) (hL : L = Lb + Ls) (τ η : ℝ) (hτ : 0 < τ)
    (hητ : 2 * η ≤ τ) (hFh : ‖Fx - Fh‖ ≤ η) (b : Idx n k) :
    ‖(Matrix.mulVec (Amat n k) (x - L) - roundVec τ Fh) b‖ ≤
      ‖(Fx - Matrix.mulVec (Amat n k) (x - L)) b‖ + (2 * η / τ) * ‖Fx b‖ +
        (2 * τ) * ((if Matrix.mulVec (Amat n k) x b ≠ 0 then 1 else 0) +
          (if Matrix.mulVec (Amat n k) Lb b ≠ 0 then 1 else 0)) +
        ‖Matrix.mulVec (Amat n k) Ls b‖ := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hFh
  have h0 := step_entry L Lb Ls x Fx Fh hL τ η (by linarith) hFh b
  have hU : (if τ < ‖Fh b‖ then η else 0) ≤ (2 * η / τ) * ‖Fx b‖ := by
    split_ifs with h
    · have h1 : ‖Fh b - Fx b‖ ≤ η := by
        have := norm_entry_le (Fx - Fh) b
        rw [Pi.sub_apply, norm_sub_rev] at this
        exact this.trans hFh
      have h2 : τ / 2 ≤ ‖Fx b‖ := by
        have := norm_sub_norm_le (Fh b) (Fx b)
        linarith
      have hτ' := hτ.ne'
      calc η = (2 * η / τ) * (τ / 2) := by field_simp
        _ ≤ (2 * η / τ) * ‖Fx b‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
    · positivity
  have hV : (if Matrix.mulVec (Amat n k) x b ≠ 0 ∨ Matrix.mulVec (Amat n k) Lb b ≠ 0 then 2 * τ else 0) ≤
      (2 * τ) * ((if Matrix.mulVec (Amat n k) x b ≠ 0 then 1 else 0) +
          (if Matrix.mulVec (Amat n k) Lb b ≠ 0 then 1 else 0)) := by
    by_cases h1 : Matrix.mulVec (Amat n k) x b = 0 <;>
      by_cases h2 : Matrix.mulVec (Amat n k) Lb b = 0 <;> simp [h1, h2] <;> linarith
  linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma pow16 : (16 : ℝ) ^ k = ((4 : ℝ) ^ k) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma pow256 : (256 : ℝ) ^ k = ((4 : ℝ) ^ k) ^ 4 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
set_option maxHeartbeats 1000000 in
lemma stage1 (L Lb Ls x Fx Fh : Idx n k → ℂ) (hL : L = Lb + Ls) (d : ℕ) (hd : 1 ≤ d)
    (hLb : ∀ i, (cnt Lb i : ℝ) ≤ d) (hcnt : ∀ i, (cnt x i : ℝ) ≤ 3 * d)
    (e c η η0 : ℝ) (he : 0 < e) (hc0 : 0 ≤ c) (hc : 1000 * 16 ^ k * c ≤ 1)
    (hLs : b1Norm (ext Ls) ≤ η0) (hη0 : 100 * 16 ^ k * η0 ≤ e)
    (hη : η * (96000 * 256 ^ k * d) ≤ e)
    (hx : b1Norm (ext (x - L)) ≤ e)
    (hR : b1Norm (ext (Fx - Matrix.mulVec (Amat n k) (x - L))) ≤ c * e) (hFh : ‖Fx - Fh‖ ≤ η) :
    b1Norm (ext ((x - Matrix.mulVec (Amat n k)⁻¹ (roundVec (e / (800 * 16 ^ k * d)) Fh)) - L)) ≤
      e / 10 := by
  set A := Amat n k with hA
  set τ := e / (800 * 16 ^ k * (d : ℝ)) with hτdef
  set K : ℝ := 4 ^ k with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  have h16 : (16 : ℝ) ^ k = K ^ 2 := pow16
  have h256 : (256 : ℝ) ^ k = K ^ 4 := pow256
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ0 : 0 < τ := by positivity
  have hτe : τ * (800 * K ^ 2 * d) = e := by
    rw [hτdef, h16]; field_simp
  have hη0' : 0 ≤ η := (norm_nonneg _).trans hFh
  have hpos : 0 < 800 * K ^ 2 * (d : ℝ) := by positivity
  set q := 2 * η / τ with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hqK : q * K ^ 2 ≤ 1 / 60 := by
    have h1 : (q * K ^ 2 * 60) * τ * (800 * K ^ 2 * d) ≤ 1 * τ * (800 * K ^ 2 * d) := by
      have e1 : (q * K ^ 2 * 60) * τ * (800 * K ^ 2 * d) = η * (96000 * K ^ 4 * d) := by
        rw [hqdef]; field_simp; ring
      rw [e1, one_mul, hτe, ← h256]; exact hη
    have h2 : q * K ^ 2 * 60 ≤ 1 :=
      le_of_mul_le_mul_right (le_of_mul_le_mul_right h1 hpos) hτ0
    linarith
  have hητ : 2 * η ≤ τ := by
    have : q ≤ 1 := by nlinarith
    have e1 : 2 * η = q * τ := by rw [hqdef]; field_simp
    rw [e1]; nlinarith
  
  set M := c * e + q * ((K + c) * e) + 2 * τ * (6 * K * d + 2 * K * d) + K * η0 with hM
  have hη00 : 0 ≤ η0 := (b1_nonneg' _).trans hLs
  have hM0 : 0 ≤ M := by positivity
  have hFx : b1Norm (ext Fx) ≤ (K + c) * e := by
    have e1 : Fx = Matrix.mulVec A (x - L) + (Fx - Matrix.mulVec A (x - L)) := by abel
    rw [e1]
    refine (b1_add_le _ _).trans ?_
    have := b1_A_le (x - L)
    nlinarith
  have hsite : ∀ i, ss (Matrix.mulVec A (x - L) - roundVec τ Fh) i ≤ M := by
    intro i
    have h1 := sS_mono (i := i) (fun b _ => stage1_entry L Lb Ls x Fx Fh hL τ η hτ0 hητ hFh b)
    rw [← ss_eq_sS] at h1
    simp only [sS_add, sS_mul, ← ss_eq_sS, ← cnt_eq_sS] at h1
    have t1 : ss (Fx - Matrix.mulVec A (x - L)) i ≤ c * e := (ss_le_b1 _ i).trans hR
    have t2 : ss Fx i ≤ (K + c) * e := (ss_le_b1 _ i).trans hFx
    have t3 : (cnt (Matrix.mulVec A x) i : ℝ) ≤ 2 * K * (3 * d) := by
      have := cnt_A_le x i
      have h' : (cnt (Matrix.mulVec A x) i : ℝ) ≤ 2 * K * (cnt x i : ℝ) := by
        rw [hK]; exact_mod_cast this
      exact h'.trans (mul_le_mul_of_nonneg_left (hcnt i) (by positivity))
    have t4 : (cnt (Matrix.mulVec A Lb) i : ℝ) ≤ 2 * K * d := by
      have := cnt_A_le Lb i
      have h' : (cnt (Matrix.mulVec A Lb) i : ℝ) ≤ 2 * K * (cnt Lb i : ℝ) := by
        rw [hK]; exact_mod_cast this
      exact h'.trans (mul_le_mul_of_nonneg_left (hLb i) (by positivity))
    have t5 : ss (Matrix.mulVec A Ls) i ≤ K * η0 :=
      (ss_le_b1 _ i).trans ((b1_A_le Ls).trans (mul_le_mul_of_nonneg_left hLs (by positivity)))
    have t2' : q * ss Fx i ≤ q * ((K + c) * e) := mul_le_mul_of_nonneg_left t2 hq0
    have t34 : 2 * τ * ((cnt (Matrix.mulVec A x) i : ℝ) + cnt (Matrix.mulVec A Lb) i) ≤
        2 * τ * (6 * K * d + 2 * K * d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    linarith
  have hB : b1Norm (ext (Matrix.mulVec A (x - L) - roundVec τ Fh)) ≤ M := b1_le_const _ _ hM0 hsite
  have eq : (x - Matrix.mulVec A⁻¹ (roundVec τ Fh)) - L =
      Matrix.mulVec A⁻¹ (Matrix.mulVec A (x - L) - roundVec τ Fh) := by
    rw [Matrix.mulVec_sub, Ainv_A]; abel
  rw [eq]
  refine (b1_Ainv_le _).trans ?_
  rw [← hK]
  have hc' : 1000 * K ^ 2 * c ≤ 1 := by rw [← h16]; exact hc
  have hη0'' : 100 * K ^ 2 * η0 ≤ e := by rw [← h16]; exact hη0
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  have u1 : K * (c * e) ≤ e / 1000 := by
    have : K * c ≤ 1 / 1000 := by nlinarith
    nlinarith
  have u2 : K * (q * ((K + c) * e)) ≤ e / 30 := by
    have : K * (K + c) ≤ 2 * K ^ 2 := by nlinarith
    have : K * (q * (K + c)) ≤ 1 / 30 := by nlinarith
    nlinarith
  have u3 : K * (2 * τ * (6 * K * d + 2 * K * d)) = e / 50 := by rw [← hτe]; ring
  have u4 : K * (K * η0) ≤ e / 100 := by nlinarith
  calc K * b1Norm (ext (Matrix.mulVec A (x - L) - roundVec τ Fh)) ≤ K * M :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ ≤ e / 10 := by rw [hM]; nlinarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma round_entry (y L Lb Ls : Idx n k → ℂ) (w : Idx n k → Prop) [DecidablePred w]
    (hL : L = Lb + Ls) (hLbw : ∀ b, ¬ w b → Lb b = 0) (hLsw : ∀ b, w b → Ls b = 0)
    (θ : ℝ) (hθ : 0 < θ) (b : Idx n k) :
    ‖(roundVec θ y - L) b‖ ≤ ‖(y - L) b‖ + (if w b then θ else 0) + ‖Ls b‖ ∧
    (if roundVec θ y b ≠ 0 then (1 : ℝ) else 0) ≤
      (if w b then 1 else 0) + θ⁻¹ * (‖(y - L) b‖ + ‖Ls b‖) := by
  have hLs' : ¬ w b → L b = Ls b := fun hb => by rw [hL, Pi.add_apply, hLbw b hb, zero_add]
  have n1 := norm_nonneg ((y - L) b)
  have n2 := norm_nonneg (Ls b)
  have p3 : 0 ≤ θ⁻¹ * (‖(y - L) b‖ + ‖Ls b‖) := by positivity
  simp only [roundVec, Pi.sub_apply] at n1 p3 ⊢
  by_cases hr : ‖y b‖ ≤ θ
  · simp only [if_pos hr]
    refine ⟨?_, ?_⟩
    · rw [zero_sub, norm_neg]
      by_cases hw : w b
      · rw [if_pos hw]
        have : ‖L b‖ ≤ ‖y b - L b‖ + ‖y b‖ := by
          have := norm_sub_le (y b) (y b - L b)
          rw [sub_sub_cancel] at this; linarith
        linarith
      · rw [if_neg hw, hLs' hw]; have := norm_nonneg (y b - Ls b); linarith
    · simp only [ne_eq, not_true_eq_false, if_false]
      split_ifs <;> linarith
  · simp only [if_neg hr]
    push Not at hr
    refine ⟨?_, ?_⟩
    · split_ifs <;> linarith
    · by_cases hw : w b
      · rw [if_pos hw]; split_ifs <;> linarith
      · rw [if_neg hw, zero_add]
        have hyL : ‖y b‖ ≤ ‖y b - L b‖ + ‖Ls b‖ := by
          have := norm_add_le (y b - L b) (L b)
          rw [sub_add_cancel] at this; rw [hLs' hw] at this ⊢; exact this
        have : 1 ≤ θ⁻¹ * (‖y b - L b‖ + ‖Ls b‖) := by
          rw [← div_eq_inv_mul, le_div_iff₀ hθ]; linarith
        split_ifs <;> linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma stage2 (y L Lb Ls : Idx n k → ℂ) (w : Idx n k → Prop) [DecidablePred w]
    (hL : L = Lb + Ls) (hLbw : ∀ b, ¬ w b → Lb b = 0) (hLsw : ∀ b, w b → Ls b = 0)
    (d : ℕ) (hd : 1 ≤ d) (hW : ∀ i, sS (fun b => if w b then (1 : ℝ) else 0) i ≤ d)
    (e η0 : ℝ) (he : 0 < e) (hLs : b1Norm (ext Ls) ≤ η0) (hη0 : 100 * η0 ≤ e)
    (hy : b1Norm (ext (y - L)) ≤ e / 10) :
    b1Norm (ext (roundVec (e / (4 * d)) y - L)) ≤ e / 2 ∧
      ∀ i, (cnt (roundVec (e / (4 * d)) y) i : ℝ) ≤ 3 * d := by
  set θ := e / (4 * (d : ℝ)) with hθdef
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ : 0 < θ := by positivity
  have hθd : θ * d = e / 4 := by rw [hθdef]; field_simp
  have hη00 : 0 ≤ η0 := (b1_nonneg' _).trans hLs
  have hent := fun b => round_entry y L Lb Ls w hL hLbw hLsw θ hθ b
  have hsW : ∀ i, sS (fun b => if w b then θ else 0) i ≤ e / 4 := by
    intro i
    have : sS (fun b => if w b then θ else 0) i = θ * sS (fun b => if w b then (1 : ℝ) else 0) i := by
      rw [← sS_mul]; congr 1; funext b; split_ifs <;> simp
    rw [this, ← hθd]; exact mul_le_mul_of_nonneg_left (hW i) hθ.le
  constructor
  · apply b1_le_const _ _ (by linarith)
    intro i
    have h1 := sS_mono (i := i) (fun b _ => (hent b).1)
    rw [← ss_eq_sS, sS_add, sS_add, ← ss_eq_sS, ← ss_eq_sS] at h1
    have := (ss_le_b1 (y - L) i).trans hy
    have := (ss_le_b1 Ls i).trans hLs
    have := hsW i
    linarith
  · intro i
    have h1 := sS_mono (i := i) (fun b _ => (hent b).2)
    rw [← cnt_eq_sS, sS_add, sS_mul, sS_add, ← ss_eq_sS, ← ss_eq_sS] at h1
    have h2 : ss (y - L) i + ss Ls i ≤ e / 10 + η0 :=
      add_le_add ((ss_le_b1 _ i).trans hy) ((ss_le_b1 _ i).trans hLs)
    have h3 : θ⁻¹ * (ss (y - L) i + ss Ls i) ≤ 2 * d := by
      rw [← div_eq_inv_mul, div_le_iff₀ hθ]
      have : 2 * (d : ℝ) * θ = e / 2 := by linarith
      linarith
    have := hW i
    linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma ext_toIdx (lam : Pauli n × Pauli n → ℂ) (h0 : ∀ Q, lam (0, Q) = 0) (hloc : IsKLocal k lam) :
    ext (toIdx (k := k) lam) = lam := by
  funext P
  unfold ext toIdx
  split_ifs with h
  · rfl
  · by_cases hP : P.1 = 0
    · have : P = (0, P.2) := Prod.ext hP rfl
      rw [this, h0]
    · by_contra hne
      exact h ⟨hP, hloc P hP (fun h' => hne h'.symm)⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma ext_sub (x y : Idx n k → ℂ) : ext (x - y) = ext x - ext y := by
  funext P
  simp only [Pi.sub_apply]
  by_cases h : P.1 ≠ 0 ∧ (pairSupport P).card ≤ k
  · rw [show ext (x - y) P = (x - y) ⟨P, h⟩ from dif_pos h, show ext x P = x ⟨P, h⟩ from dif_pos h,
      show ext y P = y ⟨P, h⟩ from dif_pos h]; rfl
  · rw [show ext (x - y) P = 0 from dif_neg h, show ext x P = 0 from dif_neg h,
      show ext y P = 0 from dif_neg h, sub_zero]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma norm_ext_le (y : Idx n k → ℂ) (Q : Pauli n × Pauli n) : ‖ext y Q‖ ≤ b1Norm (ext y) := by
  by_cases h : Q.1 ≠ 0 ∧ (pairSupport Q).card ≤ k
  · have : ext y Q = y ⟨Q, h⟩ := dif_pos h
    rw [this]; exact (norm_le_pi_norm y _).trans (norm_le_b1 y)
  · have : ext y Q = 0 := dif_neg h
    rw [this, norm_zero]; exact b1_nonneg' y
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma b1_mono (x y : Pauli n × Pauli n → ℂ) (h : ∀ P, ‖x P‖ ≤ ‖y P‖) : b1Norm x ≤ b1Norm y := by
  unfold b1Norm
  apply NNReal.coe_le_coe.2
  apply Finset.sup_mono_fun
  intro i _
  apply Finset.sum_le_sum
  intro P _
  rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]; exact h P
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma one_round (lam : Pauli n × Pauli n → ℂ) (L Lb Ls : Idx n k → ℂ) (w : Idx n k → Prop)
    [DecidablePred w] (hL : L = Lb + Ls) (hLbw : ∀ b, ¬ w b → Lb b = 0)
    (hLsw : ∀ b, w b → Ls b = 0) (d : ℕ) (hd : 1 ≤ d)
    (hW : ∀ i, sS (fun b => if w b then (1 : ℝ) else 0) i ≤ d)
    (e c η η0 : ℝ) (he : 0 < e) (hc0 : 0 ≤ c) (hc : 1000 * 16 ^ k * c ≤ 1)
    (hLs : b1Norm (ext Ls) ≤ η0) (hη0 : 100 * 16 ^ k * η0 ≤ e)
    (hη : η * (96000 * 256 ^ k * d) ≤ e) (x Fx Fh : Idx n k → ℂ)
    (hx : b1Norm (ext (x - L)) ≤ e) (hcnt : ∀ i, (cnt x i : ℝ) ≤ 3 * d)
    (hR : b1Norm (ext (Fx - Matrix.mulVec (Amat n k) (x - L))) ≤ c * e) (hFh : ‖Fx - Fh‖ ≤ η) :
    b1Norm (ext (roundVec (e / (4 * d))
        (x - Matrix.mulVec (Amat n k)⁻¹ (roundVec (e / (800 * 16 ^ k * d)) Fh)) - L)) ≤ e / 2 ∧
      ∀ i, (cnt (roundVec (e / (4 * d))
        (x - Matrix.mulVec (Amat n k)⁻¹ (roundVec (e / (800 * 16 ^ k * d)) Fh))) i : ℝ) ≤ 3 * d := by
  have hLb : ∀ i, (cnt Lb i : ℝ) ≤ d := by
    intro i
    rw [cnt_eq_sS]
    refine le_trans (sS_mono fun b _ => ?_) (hW i)
    by_cases hw : w b
    · simp only [if_pos hw]; split_ifs <;> norm_num
    · simp [hw, hLbw b hw]
  have h1 := stage1 L Lb Ls x Fx Fh hL d hd hLb hcnt e c η η0 he hc0 hc hLs hη0 hη hx hR hFh
  have h16 : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
  have hη00 : 0 ≤ η0 := (b1_nonneg' _).trans hLs
  have hη0' : 100 * η0 ≤ e := by nlinarith
  exact stage2 _ L Lb Ls w hL hLbw hLsw d hd hW e η0 he hLs hη0' h1
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma CG_nonneg (m : ℕ) : 0 ≤ CG m := by
  have := uB_nonneg m; unfold CG; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Kf_congr_y (t : ℝ) (y y' : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n)
    (h : ∀ b ∈ Y, y b = y' b) : Kf T t y Y Q = Kf T t y' Y Q := by
  have : Lsum T y Y = Lsum T y' Y := Finset.sum_congr rfl (fun b hb => by rw [h b hb])
  simp only [Kf, Ef, this]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma sum_powerset_split (s : Finset ι) (f : Finset ι → ℂ) :
    ∑ C ∈ s.powerset, f C = f ∅ + ∑ b ∈ s, f {b} +
      ∑ C ∈ s.powerset.filter (fun C => 2 ≤ C.card), f C := by
  rw [← Finset.sum_filter_add_sum_filter_not s.powerset (fun C => 2 ≤ C.card)]
  have e : s.powerset.filter (fun C => ¬ 2 ≤ C.card) = insert ∅ (s.image (fun b => {b})) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image, not_le]
    constructor
    · rintro ⟨hC, hc⟩
      interval_cases h : C.card
      · exact Or.inl (Finset.card_eq_zero.1 h)
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 h
        exact Or.inr ⟨b, hC (Finset.mem_singleton_self b), rfl⟩
    · rintro (rfl | ⟨b, hb, rfl⟩)
      · simp
      · simp [hb]
  rw [e, Finset.sum_insert, Finset.sum_image]
  · ring
  · intro a _ b _ h; simpa using h
  · simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma pairSupport_nonempty_of (a : Idx n k) : (pairSupport a.1).Nonempty := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 a.2.1
  exact ⟨j, Finset.mem_union_left _ (by simpa [support] using hj)⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma norm_le_ss (y : Idx n k → ℂ) (b : Idx n k) (i : Fin n) (hi : i ∈ pairSupport b.1) :
    ‖y b‖ ≤ ss y i := by
  classical
  unfold ss
  have := Finset.single_le_sum (f := fun c : Idx n k => if i ∈ pairSupport c.1 then ‖y c‖ else 0)
    (fun c _ => by split_ifs <;> simp) (Finset.mem_univ b)
  simpa [hi] using this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma norm_le_b1e (y : Idx n k → ℂ) (b : Idx n k) : ‖y b‖ ≤ b1Norm (ext y) := by
  obtain ⟨i, hi⟩ := pairSupport_nonempty_of b
  exact (norm_le_ss y b i hi).trans (ss_le_b1 y i)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma not_mem_pairSupport {P : Pauli n × Pauli n} {j : Fin n} (h : j ∉ pairSupport P) :
    P.1 j = 0 ∧ P.2 j = 0 := by
  simp only [pairSupport, support, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, not_or, not_not] at h
  exact h
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
open Classical in
lemma card_sub_le (V : Finset (Fin n)) :
    ((Finset.univ.filter (fun a : Idx n k => pairSupport a.1 ⊆ V)).card : ℝ) ≤ 16 ^ V.card := by
  let f : Idx n k → (V → Fin 4 × Fin 4) := fun a j => (a.1.1 j, a.1.2 j)
  have hinj : Set.InjOn f (Finset.univ.filter (fun a : Idx n k => pairSupport a.1 ⊆ V) : Set (Idx n k)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    apply Subtype.ext
    apply Prod.ext
    · funext j
      by_cases hj : j ∈ V
      · exact congrArg Prod.fst (congrFun hab ⟨j, hj⟩)
      · rw [(not_mem_pairSupport (fun h => hj (ha h))).1, (not_mem_pairSupport (fun h => hj (hb h))).1]
    · funext j
      by_cases hj : j ∈ V
      · exact congrArg Prod.snd (congrFun hab ⟨j, hj⟩)
      · rw [(not_mem_pairSupport (fun h => hj (ha h))).2, (not_mem_pairSupport (fun h => hj (hb h))).2]
  have h1 := Finset.card_le_card_of_injOn f (t := Finset.univ) (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe] at h1
  have : ((4 * 4) ^ V.card : ℕ) = (16 : ℝ) ^ V.card := by norm_num
  rw [← this]; exact_mod_cast h1
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma tsupp_card_le (C : Finset (Idx n k)) :
    (tsupp (fun b : Idx n k => b.1) C).card ≤ k * C.card := by
  unfold tsupp
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun b _ => b.2.2).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Amat_eq (a b : Idx n k) : Amat n k a b = locFourier (Lt b.1) a.1 := by
  classical
  unfold Amat
  congr 1
  unfold lindbladSuper Lt
  rw [Finset.sum_eq_single b.1]
  · have : ext (Pi.single b (1 : ℂ)) b.1 = 1 := by
      simp [ext, b.2]
    rw [this, one_smul]
  · intro P _ hP
    have : ext (Pi.single b (1 : ℂ)) P = 0 := by
      unfold ext
      split_ifs with h
      · rw [Pi.single_apply, if_neg]
        intro he; exact hP (by rw [← he])
      · rfl
    rw [this, zero_smul]
  · intro hb
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ b.1, b.2.1⟩) hb
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Wt_empty' {V : Type*} [DecidableEq V] (Z : Finset V → ℂ) : Wt Z ∅ = Z ∅ := by
  simp [Wt]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Wt_single' {V : Type*} [DecidableEq V] (Z : Finset V → ℂ) (b : V) : Wt Z {b} = Z {b} - Z ∅ := by
  unfold Wt
  have e : ({b} : Finset V).powerset = {∅, {b}} := by
    ext Y; simp [Finset.subset_singleton_iff]
  rw [e, Finset.sum_pair (Finset.singleton_nonempty b).ne_empty.symm]
  simp; ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Wa_empty (t : ℝ) (y : Idx n k → ℂ) (a : Idx n k) : Wa t y a ∅ = 0 := by
  unfold Wa; rw [Wt_empty']; exact Kf_empty _ t y a.1
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Wa_single (t : ℝ) (y : Idx n k → ℂ) (a b : Idx n k) :
    Wa t y a {b} = Kf (fun b : Idx n k => b.1) t y {b} a.1 := by
  unfold Wa; rw [Wt_single', Kf_empty, sub_zero]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Kf_univ_eq (t : ℝ) (y : Idx n k → ℂ) (a : Idx n k) :
    Kf (fun b : Idx n k => b.1) t y Finset.univ a.1 =
      ∑ b, Wa t y a {b} + ∑ C ∈ (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card),
        Wa t y a C := by
  rw [← moebius Finset.univ (fun Y => Kf (fun b : Idx n k => b.1) t y Y a.1)]
  rw [sum_powerset_split]
  change Wa t y a ∅ + ∑ b, Wa t y a {b} + _ = _
  rw [Wa_empty, zero_add]; rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma decomp (t : ℝ) (l x : Idx n k → ℂ) (a : Idx n k) :
    (FK n k t l x - (Amat n k).mulVec (x - l)) a =
      ∑ b, ((Wa t x a {b} - Wa t l a {b}) / t - Amat n k a b * (x b - l b)) +
      ∑ C ∈ (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card),
        (Wa t x a C - Wa t l a C) / t := by
  simp only [Pi.sub_apply, FK, Matrix.mulVec, dotProduct]
  rw [Kf_univ_eq, Kf_univ_eq, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma tsupp_single (b : Idx n k) : tsupp (fun b : Idx n k => b.1) {b} = pairSupport b.1 := by
  simp [tsupp]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma term1 (t g : ℝ) (ht : 0 < t) (htg : t * g ≤ 1 / 32) (l x : Idx n k → ℂ) (a b : Idx n k)
    (hxb : ‖x b‖ ≤ 2 * g) (hlb : ‖l b‖ ≤ g) :
    ‖(Wa t x a {b} - Wa t l a {b}) / t - Amat n k a b * (x b - l b)‖ ≤
      if pairSupport a.1 ⊆ pairSupport b.1 then CG k * t * (3 * g) * ‖x b - l b‖ else 0 := by
  rw [Wa_single, Wa_single]
  split_ifs with hab
  · have hg : 0 ≤ g := le_trans (norm_nonneg _) hlb
    have hu : t * ‖x b‖ ≤ 1 / 16 := by nlinarith
    have hv : t * ‖l b‖ ≤ 1 / 16 := by nlinarith
    have h := Kf_single (fun b : Idx n k => b.1) k t ht b a.1 a.2.2 (pairSupport_nonempty_of a) x
      (x b) (l b) hu hv
    rw [Function.update_eq_self] at h
    rw [Kf_congr_y _ t (Function.update x b (l b)) l {b} a.1 (fun c hc => by
      rw [Finset.mem_singleton.1 hc, Function.update_self])] at h
    rw [← Amat_eq] at h
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have e : (Kf (fun b : Idx n k => b.1) t x {b} a.1 - Kf (fun b : Idx n k => b.1) t l {b} a.1) / t
        - Amat n k a b * (x b - l b) =
        (Kf (fun b : Idx n k => b.1) t x {b} a.1 - Kf (fun b : Idx n k => b.1) t l {b} a.1 -
          t * Amat n k a b * (x b - l b)) / t := by
      field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ ht]
    refine h.trans ?_
    have hCG := CG_nonneg k
    have h3 : ‖x b‖ + ‖l b‖ ≤ 3 * g := by linarith
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hCG (sq_nonneg t))
    have hd := norm_nonneg (x b - l b)
    nlinarith
  · obtain ⟨s, hs, hsb⟩ := Finset.not_subset.1 hab
    have hsY : s ∉ tsupp (fun b : Idx n k => b.1) {b} := by rw [tsupp_single]; exact hsb
    rw [Kf_untouched _ t x {b} a.1 s hs hsY, Kf_untouched _ t l {b} a.1 s hs hsY]
    have hA : Amat n k a b = 0 := by
      by_contra hA; exact hsb (Amat_supp a b hA s hs)
    simp [hA]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Wa_zero (t : ℝ) (y : Idx n k → ℂ) (a : Idx n k) (C : Finset (Idx n k))
    (h : ¬ (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C)) : Wa t y a C = 0 := by
  rw [not_and_or] at h
  rcases h with h | h
  · obtain ⟨s, hs, hsC⟩ := Finset.not_subset.1 h
    exact Wt_Kf_cover _ t y a.1 C s hs hsC
  · unfold Unsplit at h
    push Not at h
    obtain ⟨A, hAC, h1, h2, hs⟩ := h
    exact Wt_Kf_split _ t y a.1 C A hAC h1 h2 (fun b hb c hc => hs b hb c hc)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma term2 (t : ℝ) (ht : 0 < t) (l x : Idx n k → ℂ) (hx : ∀ b, t * ‖x b‖ ≤ 1 / 16)
    (hl : ∀ b, t * ‖l b‖ ≤ 1 / 16) (a : Idx n k) (C : Finset (Idx n k)) :
    ‖(Wa t x a C - Wa t l a C) / t‖ ≤
      if pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C then
        4 * uD k * uc k ^ C.card * MC t l x C else 0 := by
  split_ifs with hg
  · have h := Wt_Kf_diff (fun b : Idx n k => b.1) k t ht x l hx hl a.1 a.2.2 C
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ ht]
    refine h.trans (le_of_eq ?_)
    unfold MC; ring
  · rw [Wa_zero t x a C hg, Wa_zero t l a C hg]; simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma R_bounds (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu0 : 0 ≤ u) (hu : 2 * t * u ≤ 1) :
    0 ≤ Real.exp (2 * t * u) - 1 ∧ Real.exp (2 * t * u) - 1 ≤ 4 * t * u := by
  have h0 : 0 ≤ 2 * t * u := by positivity
  constructor
  · have := Real.add_one_le_exp (2 * t * u); linarith
  · have h := Real.abs_exp_sub_one_le (x := 2 * t * u) (by rw [abs_of_nonneg h0]; exact hu)
    rw [abs_of_nonneg h0] at h
    have := le_abs_self (Real.exp (2 * t * u) - 1)
    linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma MC_nonneg (t : ℝ) (ht : 0 ≤ t) (l x : Idx n k → ℂ) (C : Finset (Idx n k)) : 0 ≤ MC t l x C := by
  unfold MC
  refine Finset.sum_nonneg fun b _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun c _ => ?_)
  have := Real.add_one_le_exp (2 * t * (‖x c‖ + ‖l c‖))
  have : 0 ≤ 2 * t * (‖x c‖ + ‖l c‖) := by positivity
  linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma per_a (t g : ℝ) (ht : 0 < t) (htg : t * g ≤ 1 / 32) (l x : Idx n k → ℂ)
    (hl : b1Norm (ext l) ≤ g) (hx : b1Norm (ext x) ≤ 2 * g) (i : Fin n) (a : Idx n k) :
    (if i ∈ pairSupport a.1 then ‖(FK n k t l x - (Amat n k).mulVec (x - l)) a‖ else 0) ≤
      ∑ b, (if i ∈ pairSupport a.1 ∧ pairSupport a.1 ⊆ pairSupport b.1 then
          CG k * t * (3 * g) * ‖x b - l b‖ else 0) +
      ∑ C ∈ (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card),
        (if i ∈ pairSupport a.1 ∧ (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C) then
          4 * uD k * uc k ^ C.card * MC t l x C else 0) := by
  have hg : 0 ≤ g := le_trans (b1_nonneg' l) hl
  have hxb : ∀ b, ‖x b‖ ≤ 2 * g := fun b => (norm_le_b1e x b).trans hx
  have hlb : ∀ b, ‖l b‖ ≤ g := fun b => (norm_le_b1e l b).trans hl
  have hx16 : ∀ b, t * ‖x b‖ ≤ 1 / 16 := fun b => by nlinarith [hxb b]
  have hl16 : ∀ b, t * ‖l b‖ ≤ 1 / 16 := fun b => by nlinarith [hlb b]
  by_cases hi : i ∈ pairSupport a.1
  · simp only [hi, if_true, true_and]
    rw [decomp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      exact term1 t g ht htg l x a b (hxb b) (hlb b)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => ?_)
      exact term2 t ht l x hx16 hl16 a C
  · simp only [hi, if_false, false_and, Finset.sum_const_zero, add_zero, le_refl]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma per_b (t g : ℝ) (ht : 0 < t) (hg : 0 ≤ g) (l x : Idx n k → ℂ) (i : Fin n) (b : Idx n k) :
    ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ pairSupport a.1 ⊆ pairSupport b.1 then
          CG k * t * (3 * g) * ‖x b - l b‖ else 0) ≤
      if i ∈ pairSupport b.1 then 16 ^ k * (CG k * t * (3 * g) * ‖x b - l b‖) else 0 := by
  have hc : 0 ≤ CG k * t * (3 * g) * ‖x b - l b‖ := by
    have := CG_nonneg k; positivity
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hib
  · refine mul_le_mul_of_nonneg_right ?_ hc
    have h1 : ((Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        pairSupport a.1 ⊆ pairSupport b.1)).card : ℝ) ≤
        (Finset.univ.filter (fun a : Idx n k => pairSupport a.1 ⊆ pairSupport b.1)).card := by
      exact_mod_cast Finset.card_le_card (fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
    refine h1.trans ((card_sub_le _).trans ?_)
    exact pow_le_pow_right₀ (by norm_num) b.2.2
  · have : Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        pairSupport a.1 ⊆ pairSupport b.1) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hib (h.2 h.1)
    rw [this]; simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma per_C (t : ℝ) (ht : 0 < t) (l x : Idx n k → ℂ) (i : Fin n) (C : Finset (Idx n k)) :
    ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧
        Unsplit C) then 4 * uD k * uc k ^ C.card * MC t l x C else 0) ≤
      if Anch (fun b : Idx n k => pairSupport b.1) {i} C then
        (16 ^ k) ^ C.card * (4 * uD k * uc k ^ C.card * MC t l x C) else 0 := by
  have hβ : 0 ≤ 4 * uD k * uc k ^ C.card * MC t l x C := by
    have := uD_nonneg k; have := uc_ge_one k; have := MC_nonneg t ht.le l x C; positivity
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  by_cases hex : ∃ a : Idx n k, i ∈ pairSupport a.1 ∧
      (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C)
  · obtain ⟨a0, hia, hsub, hun⟩ := hex
    have hAnch : Anch (fun b : Idx n k => pairSupport b.1) {i} C := by
      apply anch_of_unsplit (fun b : Idx n k => pairSupport b.1) {i} C hun
      obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.1 (hsub hia)
      exact ⟨b, hb, Finset.not_disjoint_iff.2 ⟨i, hib, Finset.mem_singleton_self i⟩⟩
    rw [if_pos hAnch]
    refine mul_le_mul_of_nonneg_right ?_ hβ
    have h1 : ((Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C))).card : ℝ) ≤
        (Finset.univ.filter (fun a : Idx n k =>
          pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C)).card := by
      exact_mod_cast Finset.card_le_card (fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2.1⟩)
    refine h1.trans ((card_sub_le _).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (tsupp_card_le C)
  · have : Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C)) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hex ⟨a, h⟩
    rw [this]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · positivity
    · exact le_rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma C_identity (t : ℝ) (l x : Idx n k → ℂ) (C : Finset (Idx n k)) :
    (16 ^ k) ^ C.card * (4 * uD k * uc k ^ C.card * MC t l x C) =
      4 * uD k * ∑ b ∈ C, (uc k * 16 ^ k * ‖x b - l b‖) *
        ∏ c ∈ C.erase b, (uc k * 16 ^ k * (Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1)) := by
  unfold MC
  have hb : ∀ b ∈ C, (uc k * 16 ^ k * ‖x b - l b‖) *
      ∏ c ∈ C.erase b, (uc k * 16 ^ k * (Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1)) =
      (uc k * 16 ^ k) ^ C.card * (‖x b - l b‖ *
        ∏ c ∈ C.erase b, (Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1)) := by
    intro b hbC
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.card_erase_add_one hbC, pow_succ]
    ring
  rw [Finset.sum_congr rfl hb, ← Finset.mul_sum, mul_pow]
  ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma KK_pos (k : ℕ) : 0 < KK k := by
  have := uD_nonneg k; have := uc_ge_one k; have := CG_nonneg k
  unfold KK; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma KK_ge (k : ℕ) : 32 ≤ KK k ∧ 48 * Real.exp 1 * k * (uc k * 16 ^ k) ≤ KK k ∧
    3 * 16 ^ k * CG k + 384 * Real.exp 3 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 ≤ KK k := by
  have h1 : 0 ≤ 48 * Real.exp 1 * k * (uc k * 16 ^ k) := by have := uc_ge_one k; positivity
  have h2 : 0 ≤ 3 * 16 ^ k * CG k := by have := CG_nonneg k; positivity
  have h3 : 0 ≤ 384 * Real.exp 3 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 := by
    have := uD_nonneg k; positivity
  unfold KK
  refine ⟨by linarith, by linarith, by linarith⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma per_i (k : ℕ) (hk : 1 ≤ k) (t g : ℝ) (ht : 0 < t) (hg : 0 < g) (htg : t * g ≤ 1 / KK k)
    (l x : Idx n k → ℂ) (hl : b1Norm (ext l) ≤ g) (hx : b1Norm (ext x) ≤ 2 * g) (i : Fin n) :
    ss (FK n k t l x - (Amat n k).mulVec (x - l)) i ≤
      KK k * (t * g) * b1Norm (ext (x - l)) := by
  set q : ℝ := uc k * 16 ^ k with hq
  set B : ℝ := b1Norm (ext (x - l)) with hB
  have hq1 : 1 ≤ q := by
    have := uc_ge_one k; have : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num); nlinarith
  have hB0 : 0 ≤ B := b1_nonneg' _
  have hKK := KK_pos k
  have he1 := Real.exp_pos 1
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htg0 : 0 ≤ t * g := by positivity
  have hKtg : KK k * (t * g) ≤ 1 := by rw [le_div_iff₀ hKK] at htg; linarith
  have hKge : ∀ c : ℝ, 0 ≤ c → c ≤ KK k → c * (t * g) ≤ 1 := fun c hc hcK =>
    (mul_le_mul_of_nonneg_right hcK htg0).trans hKtg
  have huD := uD_nonneg k; have hCG := CG_nonneg k
  have h32 : t * g ≤ 1 / 32 := by
    have := hKge 32 (by norm_num) (KK_ge k).1; linarith
  have hxb : ∀ b, ‖x b‖ ≤ 2 * g := fun b => (norm_le_b1e x b).trans hx
  have hlb : ∀ b, ‖l b‖ ≤ g := fun b => (norm_le_b1e l b).trans hl
  
  rw [ss_eq_sum]
  refine (Finset.sum_le_sum fun a _ => per_a t g ht h32 l x hl hx i a).trans ?_
  rw [Finset.sum_add_distrib]
  have T1 : ∑ b : Idx n k, ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ pairSupport a.1 ⊆ pairSupport b.1 then
      CG k * t * (3 * g) * ‖x b - l b‖ else 0) ≤ (3 * 16 ^ k * CG k) * (t * g) * B := by
    refine (Finset.sum_le_sum fun b _ => per_b t g ht hg.le l x i b).trans ?_
    have e : ∑ b : Idx n k, (if i ∈ pairSupport b.1 then 16 ^ k * (CG k * t * (3 * g) * ‖x b - l b‖) else 0)
        = (3 * 16 ^ k * CG k) * (t * g) * ss (x - l) i := by
      rw [ss_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp only [Pi.sub_apply]; ring
      · simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (ss_le_b1 _ i) (by positivity)
  have T2 : ∑ C ∈ (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card),
      ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧
        Unsplit C) then 4 * uD k * uc k ^ C.card * MC t l x C else 0) ≤
      (384 * Real.exp 3 * k ^ 2 * uD k * q ^ 2) * (t * g) * B := by
    refine (Finset.sum_le_sum fun C _ => per_C t ht l x i C).trans ?_
    have ef : ∀ f : Finset (Idx n k) → ℝ,
        ∑ C ∈ (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card),
          (if Anch (fun b : Idx n k => pairSupport b.1) {i} C then f C else 0) =
        ∑ C ∈ (Finset.univ : Finset (Finset (Idx n k))).filter
          (fun C => Anch (fun b : Idx n k => pairSupport b.1) {i} C ∧ 2 ≤ C.card), f C := by
      intro f
      rw [Finset.powerset_univ, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases h1 : Anch (fun b : Idx n k => pairSupport b.1) {i} C <;>
        by_cases h2 : 2 ≤ C.card <;> simp [h1, h2]
    rw [ef, Finset.sum_congr rfl fun C _ => C_identity t l x C, ← Finset.mul_sum]
    
    set w : Idx n k → ℝ := fun c => q * (Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1) with hw
    set v : Idx n k → ℝ := fun b => q * ‖x b - l b‖ with hv
    have hRb : ∀ c, 0 ≤ Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1 ∧
        Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1 ≤ 4 * t * (‖x c‖ + ‖l c‖) := fun c =>
      R_bounds t ht.le _ (by positivity) (by nlinarith [hxb c, hlb c])
    have hw0 : ∀ b, 0 ≤ w b := fun b => mul_nonneg (by linarith) (hRb b).1
    have hv0 : ∀ b, 0 ≤ v b := fun b => mul_nonneg (by linarith) (norm_nonneg _)
    have hG : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Idx n k => j ∈ pairSupport b.1), w b ≤
        12 * q * (t * g) := by
      intro j
      rw [Finset.sum_filter]
      have h1 : ∑ b : Idx n k, (if j ∈ pairSupport b.1 then w b else 0) ≤
          ∑ b : Idx n k, (q * (4 * t)) * ((if j ∈ pairSupport b.1 then ‖x b‖ else 0) +
            (if j ∈ pairSupport b.1 then ‖l b‖ else 0)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · simp only [hw]; nlinarith [(hRb b).2]
        · simp
      refine h1.trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← ss_eq_sum, ← ss_eq_sum]
      have := (ss_le_b1 x j).trans hx
      have := (ss_le_b1 l j).trans hl
      have : 0 ≤ q * (4 * t) := by positivity
      nlinarith
    have hD : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Idx n k => j ∈ pairSupport b.1), v b ≤
        q * B := by
      intro j
      rw [Finset.sum_filter]
      have e : ∑ b : Idx n k, (if j ∈ pairSupport b.1 then v b else 0) = q * ss (x - l) j := by
        rw [ss_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp [hv]
      rw [e]; exact mul_le_mul_of_nonneg_left (ss_le_b1 _ j) (by linarith)
    have hsmall : 4 * Real.exp 1 * k * (12 * q * (t * g)) ≤ 1 := by
      have := hKge (48 * Real.exp 1 * k * q) (by positivity) (by rw [hq]; exact (KK_ge k).2.1)
      nlinarith
    have hm := anch_marked_le (fun b : Idx n k => pairSupport b.1) w v hw0 hv0 k hk (fun b => b.2.2)
      (12 * q * (t * g)) (q * B) (by positivity) (by positivity) hG hD hsmall i
    calc 4 * uD k * ∑ C ∈ Finset.univ.filter
          (fun C => Anch (fun b : Idx n k => pairSupport b.1) {i} C ∧ 2 ≤ C.card),
          ∑ b ∈ C, v b * ∏ c ∈ C.erase b, w c
        ≤ 4 * uD k * (8 * Real.exp 3 * k ^ 2 * (12 * q * (t * g)) * (q * B)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (384 * Real.exp 3 * k ^ 2 * uD k * q ^ 2) * (t * g) * B := by ring
  have hsum : (3 * 16 ^ k * CG k) * (t * g) * B + (384 * Real.exp 3 * k ^ 2 * uD k * q ^ 2) * (t * g) * B
      ≤ KK k * (t * g) * B := by
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ htg0) hB0
    rw [hq]; exact (KK_ge k).2.2
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Idx n k))) (t := (Finset.univ : Finset (Idx n k))),
    Finset.sum_comm (s := (Finset.univ : Finset (Idx n k)))
      (t := (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card))]
  linarith [T1, T2]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma letterMul_zero_left (b : Fin 4) : letterMul 0 b = b := by
  fin_cases b <;> rfl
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
variable {n : ℕ}
lemma pairSupport_prod (A P2 : Pauli n) (hA : A ∈ paulisOn (support P2)) :
    pairSupport (A, pauliProd A P2) = support P2 := by
  simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  ext i
  simp only [pairSupport, Finset.mem_union, mem_support_iff, pauliProd]
  constructor
  · rintro (h | h)
    · exact (mem_support_iff P2 i).1 (hA ((mem_support_iff A i).2 h))
    · intro hP; apply h; rw [hP]
      by_cases ha : A i = 0
      · rw [ha]; rfl
      · exact absurd ((mem_support_iff P2 i).1 (hA ((mem_support_iff A i).2 ha))) (by simpa using hP)
  · intro h
    by_cases ha : A i = 0
    · right; rw [ha, letterMul_zero_left]; exact h
    · left; exact ha
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma tp_of_mem_Ann {g : Super (Qubits n) (Qubits n)} (hg : g ∈ Ann) :
    ∀ X : Op (Qubits n), (applySuper (NormedSpace.exp g) X).trace = X.trace := by
  intro X
  have h := exp_sub_one_mem_Ann hg X
  rw [applySuper_sub, ntr_sub', applySuper_oneD, sub_eq_zero] at h
  unfold ntr at h
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp at h
  exact h
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma Lsum_mem_Ann' {ι : Type*} (T : ι → Pauli n × Pauli n) (y : ι → ℂ) (Y : Finset ι) :
    Lsum T y Y ∈ Ann :=
  Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Lt_mem_Ann _)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
theorem Ef_I_eq {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n) (t : ℝ) (y : ι → ℂ)
    (Y : Finset ι) (P2 : Pauli n) (hP2 : P2 ≠ 0) :
    Ef T t y Y (0, P2) = - ∑ A ∈ (paulisOn (support P2)).erase 0,
      pauliPhase A P2 * Ef T t y Y (A, pauliProd A P2) :=
  locFourier_I_eq _ (tp_of_mem_Ann (Submodule.smul_mem _ _ (Lsum_mem_Ann' T y Y))) P2 hP2
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma uS_nonneg (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : 0 ≤ uS m M := by
  induction m with
  | zero => simp [uS]
  | succ m ih =>
    simp only [uS]
    exact add_nonneg hM (mul_nonneg (by positivity) (mul_nonneg ih hM))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma uL_nonneg (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : 0 ≤ uL m M := by
  induction m with
  | zero => simp [uL]
  | succ m ih =>
    simp only [uL]
    have := uS_nonneg m M hM
    exact add_nonneg zero_le_one (mul_nonneg (by positivity) (add_nonneg (mul_nonneg ih hM) this))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma lindbladSuper_ext_eq (y : Idx n k → ℂ) :
    lindbladSuper (ext y) = Lsum (fun b : Idx n k => b.1) y Finset.univ := by
  classical
  unfold lindbladSuper Lsum Lt
  set X : Pauli n × Pauli n → Super (Qubits n) (Qubits n) := fun P =>
    leftRight (pauliMatrix P.1) (pauliMatrix P.2) -
      (1 / 2 : ℂ) • (leftRight (pauliMatrix P.2 * pauliMatrix P.1) 1 +
        leftRight 1 (pauliMatrix P.2 * pauliMatrix P.1)) with hX
  have h1 : ∀ b : Idx n k, y b • X b.1 = ext y b.1 • X b.1 := by
    intro b
    have : ext y b.1 = y b := by simp [ext, b.2]
    rw [this]
  change ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0), ext y P • X P =
    ∑ b : Idx n k, y b • X b.1
  simp_rw [h1]
  rw [← Finset.sum_subtype (Finset.univ.filter
      (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ (pairSupport P).card ≤ k))
      (by intro x; simp) (fun P => ext y P • X P)]
  symm
  apply Finset.sum_subset
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    exact hP.1
  · intro P _ hP
    have : ext y P = 0 := by
      unfold ext
      rw [dif_neg]
      intro h; exact hP (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [this, zero_smul]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma expVec_eq_Ef (t : ℝ) (y : Idx n k → ℂ) (a : Idx n k) :
    expVec t y a = Ef (fun b : Idx n k => b.1) t y Finset.univ a.1 := by
  unfold expVec evolution Ef
  rw [lindbladSuper_ext_eq]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma ext_expVec (t : ℝ) (y : Idx n k → ℂ) (P : Pauli n × Pauli n) (h1 : P.1 ≠ 0)
    (h2 : (pairSupport P).card ≤ k) :
    ext (expVec t y) P = Ef (fun b : Idx n k => b.1) t y Finset.univ P := by
  unfold ext
  rw [dif_pos ⟨h1, h2⟩, expVec_eq_Ef]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Eext_exact (t : ℝ) (y : Idx n k → ℂ) (P : Pauli n × Pauli n)
    (hP : (pairSupport P).card ≤ k) :
    Eext n k (expVec t y) P = Ef (fun b : Idx n k => b.1) t y Finset.univ P := by
  obtain ⟨P1, P2⟩ := P
  unfold Eext
  by_cases h1 : P1 = 0
  · subst h1
    rw [if_pos rfl]
    by_cases h2 : P2 = 0
    · subst h2
      rw [if_pos rfl, Ef_triv]
    · rw [if_neg h2, Ef_I_eq _ _ _ _ _ h2]
      congr 1
      apply Finset.sum_congr rfl
      intro A hA
      have hA0 : A ≠ 0 := Finset.ne_of_mem_erase hA
      have hAm := Finset.mem_of_mem_erase hA
      have hs : pairSupport ((0 : Pauli n), P2) = support P2 := by
        simp [pairSupport, support_zero']
      rw [ext_expVec t y _ hA0 (by rw [pairSupport_prod A P2 hAm, ← hs]; exact hP)]
  · rw [if_neg h1, ext_expVec t y _ h1 hP]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Khat_exact (t : ℝ) (y : Idx n k → ℂ) (a : Idx n k) :
    Khat n k (expVec t y) a = Kf (fun b : Idx n k => b.1) t y Finset.univ a.1 := by
  unfold Khat Kf
  apply urs_congr
  intro U _
  apply Eext_exact
  rw [pairSupport_rpair]
  exact (Finset.card_le_card Finset.inter_subset_left).trans a.2.2
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma FKhat_exact (t : ℝ) (l x : Idx n k → ℂ) :
    FKhat n k t (expVec t x) (expVec t l) = FK n k t l x := by
  funext a
  unfold FKhat FK
  rw [Khat_exact, Khat_exact]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma CK_nonneg (k : ℕ) : 0 ≤ CK k :=
  mul_nonneg (uL_nonneg _ _ (by positivity)) (by positivity)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma norm_ext_sub_le (e f : Idx n k → ℂ) (P : Pauli n × Pauli n) :
    ‖ext e P - ext f P‖ ≤ ‖e - f‖ := by
  unfold ext
  split_ifs with h
  · exact norm_le_pi_norm (e - f) ⟨P, h⟩
  · rw [sub_zero, norm_zero]; exact norm_nonneg _
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Eext_sub_le (e f : Idx n k → ℂ) (P : Pauli n × Pauli n) :
    ‖Eext n k e P - Eext n k f P‖ ≤ 4 ^ (pairSupport P).card * ‖e - f‖ := by
  have h0 : 0 ≤ ‖e - f‖ := norm_nonneg _
  obtain ⟨P1, P2⟩ := P
  unfold Eext
  by_cases h1 : P1 = 0
  · subst h1
    simp only [if_true]
    by_cases h2 : P2 = 0
    · subst h2
      simp only [if_true, sub_self, norm_zero]; positivity
    · simp only [if_neg h2]
      have hs : pairSupport ((0 : Pauli n), P2) = support P2 := by
        simp [pairSupport, support_zero']
      rw [hs, neg_sub_neg, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ A ∈ (paulisOn (support P2)).erase 0,
          ‖pauliPhase A P2 * ext f (A, pauliProd A P2) - pauliPhase A P2 * ext e (A, pauliProd A P2)‖
            ≤ ‖e - f‖ := by
        intro A _
        rw [← mul_sub, norm_mul, norm_pauliPhase, one_mul, norm_sub_rev]
        exact norm_ext_sub_le e f _
      refine (Finset.sum_le_sum hb).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ h0
      have := Finset.card_erase_le (s := paulisOn (support P2)) (a := 0)
      rw [card_paulisOn] at this
      exact_mod_cast this
  · simp only [if_neg h1]
    exact (norm_ext_sub_le e f _).trans (le_mul_of_one_le_left h0 (one_le_pow₀ (by norm_num)))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma exp_sub_one_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x - 1 ≤ Real.exp 1 * x := by
  have a := Real.add_one_le_exp (-x)
  have b : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have c : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.2 h1
  have d := Real.exp_pos x
  nlinarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Ef_le_three (hk : 1 ≤ k) (t B : ℝ) (ht : 0 ≤ t) (htB : 18 * k * t * B ≤ 1)
    (y : Idx n k → ℂ) (hy : b1Norm (ext y) ≤ B) (Q : Pauli n × Pauli n)
    (hQ : (pairSupport Q).card ≤ k) :
    ‖Ef (fun b : Idx n k => b.1) t y Finset.univ Q‖ ≤ 3 := by
  classical
  have hB0 : 0 ≤ B := (b1_nonneg' _).trans hy
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he1 := Real.exp_one_lt_d9
  have he2 := Real.exp_one_gt_d9
  have hx1 : 2 * t * B ≤ 1 := by nlinarith [mul_nonneg ht hB0]
  set G : ℝ := 2 * t * Real.exp 1 * B with hG
  have hGb : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Idx n k => j ∈ pairSupport b.1),
      (Real.exp (2 * t * ‖y b‖) - 1) ≤ G := by
    intro j
    have hb : ∀ b ∈ Finset.univ.filter (fun b : Idx n k => j ∈ pairSupport b.1),
        Real.exp (2 * t * ‖y b‖) - 1 ≤ 2 * t * Real.exp 1 * ‖y b‖ := by
      intro b _
      have h1 : 2 * t * ‖y b‖ ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left ((norm_le_b1e y b).trans hy) (by positivity)) hx1
      have := exp_sub_one_le (2 * t * ‖y b‖) (by positivity) h1
      linarith
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum, hG]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ∑ b ∈ Finset.univ.filter (fun b : Idx n k => j ∈ pairSupport b.1), ‖y b‖ = ss y j := by
      rw [ss_eq_sum, Finset.sum_filter]
    rw [this]; exact (ss_le_b1 y j).trans hy
  have hG0 : 0 ≤ G := by positivity
  have hkG : Real.exp 1 * k * G ≤ 1 := by
    rw [hG]
    have : Real.exp 1 * Real.exp 1 ≤ 9 := by nlinarith
    have h2 : 0 ≤ k * t * B := by positivity
    nlinarith
  have hb := Ef_univ_bound (fun b : Idx n k => b.1) k (fun b => b.2.2) t ht y G hGb (Real.exp 1)
    (Real.exp_le_exp.2 hkG) Q
  refine hb.trans ?_
  have : Real.exp 1 * (pairSupport Q).card * G ≤ 1 := by
    refine le_trans ?_ hkG
    have hc : ((pairSupport Q).card : ℝ) ≤ k := by exact_mod_cast hQ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Real.exp_pos 1).le) hG0
  exact (Real.exp_le_exp.2 this).trans (by linarith)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
theorem Khat_close (hk : 1 ≤ k) (t B : ℝ) (ht : 0 ≤ t) (htB : 18 * k * t * B ≤ 1)
    (y : Idx n k → ℂ) (hy : b1Norm (ext y) ≤ B) (e : Idx n k → ℂ) (θ : ℝ) (hθ1 : θ ≤ 1)
    (he : ‖e - expVec t y‖ ≤ θ) (a : Idx n k) :
    ‖Khat n k e a - Khat n k (expVec t y) a‖ ≤ CK k * θ := by
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans he
  have hcard : ∀ U ⊆ pairSupport a.1, (pairSupport (rpair U a.1)).card ≤ k := by
    intro U _
    rw [pairSupport_rpair]
    exact (Finset.card_le_card Finset.inter_subset_left).trans a.2.2
  have hδ : ∀ U ⊆ pairSupport a.1,
      ‖Eext n k e (rpair U a.1) - Eext n k (expVec t y) (rpair U a.1)‖ ≤ 4 ^ k * θ := by
    intro U hU
    refine (Eext_sub_le _ _ _).trans ?_
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (hcard U hU)) he (norm_nonneg _)
      (by positivity)
  have hE' : ∀ U ⊆ pairSupport a.1, ‖Eext n k (expVec t y) (rpair U a.1)‖ ≤ 4 * 4 ^ k := by
    intro U hU
    rw [Eext_exact t y _ (hcard U hU)]
    exact (Ef_le_three hk t B ht htB y hy _ (hcard U hU)).trans (by linarith)
  have hE : ∀ U ⊆ pairSupport a.1, ‖Eext n k e (rpair U a.1)‖ ≤ 4 * 4 ^ k := by
    intro U hU
    have h1 := norm_le_insert' (Eext n k e (rpair U a.1)) (Eext n k (expVec t y) (rpair U a.1))
    rw [Eext_exact t y _ (hcard U hU)] at h1
    have h2 := Ef_le_three hk t B ht htB y hy _ (hcard U hU)
    have h3 := hδ U hU
    rw [Eext_exact t y _ (hcard U hU)] at h3
    have h5 : 4 ^ k * θ ≤ 4 ^ k := by
      have := mul_le_mul_of_nonneg_left hθ1 (show (0:ℝ) ≤ 4 ^ k by positivity)
      linarith
    linarith
  unfold Khat
  have := urs_lip k (4 * 4 ^ k) (by linarith) _ _ (pairSupport a.1) a.2.2 hE hE' (4 ^ k * θ) hδ
  refine this.trans (le_of_eq ?_)
  unfold CK; ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
theorem cor53K' (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (g t : ℝ) (hg : 0 < g) (ht : 0 < t)
    (htg : t * g ≤ 1 / KK k) (l x : Idx N k → ℂ) (hl : b1Norm (ext l) ≤ g)
    (hx : b1Norm (ext x) ≤ 2 * g) :
    b1Norm (ext (FK N k t l x - (Amat N k).mulVec (x - l))) ≤
      (t * g * KK k) * b1Norm (ext (x - l)) := by
  have hKK := KK_pos k
  have hB0 : 0 ≤ b1Norm (ext (x - l)) := b1_nonneg' _
  refine b1_le_const _ _ (by positivity) fun i => ?_
  refine (per_i k hk t g ht hg htg l x hl hx i).trans (le_of_eq ?_)
  ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
theorem alg4_abstract' (n k : ℕ) (hk : 1 ≤ k) (g ε : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hεg : ε < g) (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam)
    (hloc : IsKLocal k lam) (hB1 : b1Norm lam ≤ g) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ApproxDegLe (ε / (100 * 16 ^ k)) lam d)
    (F : (Idx n k → ℂ) → (Idx n k → ℂ)) (c : ℝ) (hc0 : 0 ≤ c) (hc : 1000 * 16 ^ k * c ≤ 1)
    (hF : ∀ x : Idx n k → ℂ, b1Norm (ext x) ≤ 2 * g →
      b1Norm (ext (F x - Matrix.mulVec (Amat n k) (x - toIdx lam))) ≤ c * b1Norm (ext (x - toIdx lam)))
    (η : ℝ) (hη : 0 < η) (hη' : η < ε / (96000 * 256 ^ k * d))
    (Fhat : ℕ → (Idx n k → ℂ) → (Idx n k → ℂ))
    (hFh : ∀ j < ⌈Real.logb 2 (g / ε)⌉₊, b1Norm (ext (alg4Iter n k d g Fhat j)) ≤ 2 * g →
      ‖F (alg4Iter n k d g Fhat j) - Fhat j (alg4Iter n k d g Fhat j)‖ ≤ η) :
    b1Norm (ext (alg4Iter n k d g Fhat ⌈Real.logb 2 (g / ε)⌉₊) - lam) ≤ ε ∧
      ∀ Q : Pauli n × Pauli n,
        ‖ext (alg4Iter n k d g Fhat ⌈Real.logb 2 (g / ε)⌉₊) Q - lam Q‖ ≤ ε := by
  set T := ⌈Real.logb 2 (g / ε)⌉₊ with hT
  set L : Idx n k → ℂ := toIdx lam with hLdef
  have hextL : ext L = lam := ext_toIdx lam hlam.1 hloc
  have hBL : b1Norm (ext L) ≤ g := by rw [hextL]; exact hB1
  obtain ⟨μ, hμ1, hμ2⟩ := hdeg
  set η0 : ℝ := ε / (100 * 16 ^ k) with hη0def
  have h16 : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
  have h256 : (1 : ℝ) ≤ 256 ^ k := one_le_pow₀ (by norm_num)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let w : Idx n k → Prop := fun b => μ b.1 ≠ 0
  let Lb : Idx n k → ℂ := fun b => if μ b.1 ≠ 0 then L b else 0
  let Ls : Idx n k → ℂ := fun b => if μ b.1 ≠ 0 then 0 else L b
  have hL : L = Lb + Ls := by
    funext b; simp only [Pi.add_apply, Lb, Ls]; split_ifs <;> simp
  have hLbw : ∀ b, ¬ w b → Lb b = 0 := fun b hb => by simp only [Lb]; rw [if_neg hb]
  have hLsw : ∀ b, w b → Ls b = 0 := fun b hb => by simp only [Ls]; rw [if_pos hb]
  have hLs : b1Norm (ext Ls) ≤ η0 := by
    refine le_trans (b1_mono _ _ fun P => ?_) hμ1.le
    unfold ext
    split_ifs with h
    · simp only [Ls, hLdef, toIdx, Pi.sub_apply]
      by_cases hm : μ P = 0
      · simp [hm]
      · simp [hm]
    · simp
  have hW : ∀ i, sS (fun b => if w b then (1 : ℝ) else 0) i ≤ d := by
    intro i
    have hdi : (Finset.univ.filter fun P : Pauli n × Pauli n =>
        P.1 ≠ 0 ∧ i ∈ pairSupport P ∧ μ P ≠ 0).card ≤ deg μ := by
      unfold deg
      exact Finset.le_sup (f := fun i : Fin n => (Finset.univ.filter fun P : Pauli n × Pauli n =>
        P.1 ≠ 0 ∧ i ∈ pairSupport P ∧ μ P ≠ 0).card) (Finset.mem_univ i)
    have hc1 : sS (fun b => if w b then (1 : ℝ) else 0) i =
        ((Finset.univ.filter fun b : Idx n k => i ∈ pairSupport b.1 ∧ μ b.1 ≠ 0).card : ℝ) := by
      unfold sS
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h1 : i ∈ pairSupport b.1 <;> by_cases h2 : μ b.1 = 0 <;> simp [w, h1, h2]
    have hc2 : (Finset.univ.filter fun b : Idx n k => i ∈ pairSupport b.1 ∧ μ b.1 ≠ 0).card ≤
        (Finset.univ.filter fun P : Pauli n × Pauli n =>
          P.1 ≠ 0 ∧ i ∈ pairSupport P ∧ μ P ≠ 0).card := by
      apply Finset.card_le_card_of_injOn (fun b => b.1)
      · intro b hb
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb ⊢
        exact ⟨b.2.1, hb⟩
      · intro a _ b _ h
        exact Subtype.ext h
    rw [hc1]
    exact_mod_cast (hc2.trans hdi).trans hμ2
  
  have key : ∀ j, j ≤ T → b1Norm (ext (alg4Iter n k d g Fhat j - L)) ≤ g / 2 ^ j ∧
      ∀ i, (cnt (alg4Iter n k d g Fhat j) i : ℝ) ≤ 3 * d := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun i => ?_⟩
      · simp only [alg4Iter, zero_sub, b1_neg, pow_zero, div_one]; exact hBL
      · simp [alg4Iter, cnt]
    | succ j ih =>
      intro hj
      have hjT : j < T := hj
      obtain ⟨ih1, ih2⟩ := ih (le_of_lt hjT)
      set e : ℝ := g / 2 ^ j with he
      have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have he0 : 0 < e := by positivity
      have heg : e ≤ g := div_le_self hg.le h2j
      have hεe : ε < e := by
        have h1 : (j : ℝ) < Real.logb 2 (g / ε) := Nat.lt_ceil.1 hjT
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast,
          lt_div_iff₀ hε] at h1
        rw [he, lt_div_iff₀ (by positivity)]; linarith
      set x := alg4Iter n k d g Fhat j with hx
      have hxB : b1Norm (ext x) ≤ 2 * g := by
        have e1 : x = (x - L) + L := by abel
        rw [e1]; refine (b1_add_le _ _).trans ?_; linarith
      have hR : b1Norm (ext (F x - Matrix.mulVec (Amat n k) (x - L))) ≤ c * e :=
        (hF x hxB).trans (mul_le_mul_of_nonneg_left ih1 hc0)
      have hη0 : 100 * 16 ^ k * η0 ≤ e := by
        rw [hη0def]; field_simp; linarith
      have hηe : η * (96000 * 256 ^ k * d) ≤ e := by
        have hp : (0 : ℝ) < 96000 * 256 ^ k * d := by positivity
        rw [lt_div_iff₀ hp] at hη'; linarith
      have hstep := one_round lam L Lb Ls w hL hLbw hLsw d hd hW e c η η0 he0 hc0 hc hLs hη0 hηe
        x (F x) (Fhat j x) ih1 ih2 hR (hFh j hjT hxB)
      have hx1 : alg4Iter n k d g Fhat (j + 1) = roundVec (e / (4 * d))
          (x - Matrix.mulVec (Amat n k)⁻¹ (roundVec (e / (800 * 16 ^ k * d)) (Fhat j x))) := rfl
      rw [hx1]
      refine ⟨hstep.1.trans (le_of_eq ?_), hstep.2⟩
      rw [he, pow_succ]; field_simp
  have hfin := (key T le_rfl).1
  have hgT : g / 2 ^ T ≤ ε := by
    have h1 : Real.logb 2 (g / ε) ≤ (T : ℝ) := Nat.le_ceil _
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast,
      div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]; linarith
  have hmain : b1Norm (ext (alg4Iter n k d g Fhat T) - lam) ≤ ε := by
    rw [← hextL, ← ext_sub]; exact hfin.trans hgT
  refine ⟨hmain, fun Q => ?_⟩
  have := norm_ext_le (alg4Iter n k d g Fhat T - L) Q
  rw [ext_sub, hextL] at this
  exact this.trans hmain
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma KK_le_KKq (k : ℕ) : KK k ≤ KKq k := by
  have e1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have e3 : Real.exp 3 ≤ 21 := by
    have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have := Real.exp_one_lt_d9
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ ≤ 21 := by norm_num
  have hu : 0 ≤ uc k * 16 ^ k := mul_nonneg (le_trans zero_le_one (uc_ge_one k)) (by positivity)
  have hD := uD_nonneg k
  unfold KK KKq
  have a1 : 48 * Real.exp 1 * k * (uc k * 16 ^ k) ≤ 48 * 3 * k * (uc k * 16 ^ k) := by
    have : 0 ≤ (k : ℝ) * (uc k * 16 ^ k) := by positivity
    nlinarith
  have a2 : 384 * Real.exp 3 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 ≤
      384 * 21 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 := by
    have : 0 ≤ (k : ℝ) ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 := by positivity
    nlinarith
  linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma c0K_pos (k : ℕ) (hk : 1 ≤ k) : 0 < c0K k := by
  have := lt_of_lt_of_le (KK_pos k) (KK_le_KKq k)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold c0K
  exact lt_min (by positivity) (by positivity)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma C1K_pos (k : ℕ) (hk : 1 ≤ k) : 0 < C1K k := by
  have := c0K_pos k hk
  have := CK_nonneg k
  unfold C1K; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma c0K_le_one (k : ℕ) (hk : 1 ≤ k) : c0K k ≤ 1 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (min_le_right _ _).trans ?_
  rw [div_le_one (by positivity)]; linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma one_le_C1K (k : ℕ) (hk : 1 ≤ k) : 1 ≤ C1K k := by
  have h0 := c0K_pos k hk
  have h1 := c0K_le_one k hk
  have := CK_nonneg k
  have h256 : (1 : ℝ) ≤ 256 ^ k := one_le_pow₀ (by norm_num)
  unfold C1K
  rw [le_div_iff₀ h0]
  nlinarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.step {k n : ℕ} {p : ℤ} {s0 s s' : MState} (h : EF k n p s0 s)
    (hP : ∀ q, Kp q → s'.core.ptrs q = s.core.ptrs q) (hR : ∀ q, Kr q → s'.core.regs q = s.core.regs q)
    (hI : ∀ w, ¬ InZones k w → s'.intMem w = s.intMem w)
    (hM : ∀ w, NotMb k n p w → s'.core.mem w = s.core.mem w) : EF k n p s0 s' :=
  ⟨fun q hq => (hP q hq).trans (h.ptrs q hq), fun q hq => (hR q hq).trans (h.regs q hq),
    fun w hw => (hI w hw).trans (h.int w hw), fun w hw => (hM w hw).trans (h.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.tick {k n : ℕ} {p : ℤ} {s0 s : MState} (h : EF k n p s0 s) : EF k n p s0 (Mach.tick s) :=
  ⟨h.ptrs, h.regs, h.int, h.mem⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_nil' : sq [] = skp := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_one' (a : Stmt2) : sq [a] = a := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_cc' (a b : Stmt2) (l : List Stmt2) : sq (a :: b :: l) = .seq a (sq (b :: l)) := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.trans {p : ℤ} {s0 s1 s2 : MState} (h1 : Bs k n p s0 s1) (h2 : Bs k n p s1 s2) : Bs k n p s0 s2 :=
  ⟨fun q hq => (h2.ptrs q hq).trans (h1.ptrs q hq), fun q hq => (h2.regs q hq).trans (h1.regs q hq),
    fun w hw => (h2.int w hw).trans (h1.int w hw), fun w hw => (h2.mem w hw).trans (h1.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.tick {p : ℤ} {s0 s : MState} (h : Bs k n p s0 s) : Bs k n p s0 (Mach.tick s) :=
  ⟨fun q hq => h.ptrs q hq, fun q hq => h.regs q hq, fun w hw => h.int w hw, fun w hw => h.mem w hw⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma FrM.trans {y1 y2 y3 : MState} (h1 : FrM k y1 y2) (h2 : FrM k y2 y3) : FrM k y1 y3 :=
  ⟨fun q hq => (h2.1 q hq).trans (h1.1 q hq), fun q hq => (h2.2.1 q hq).trans (h1.2.1 q hq),
    fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.trans {p : ℤ} {Z : ℂ} {y1 y2 y3 : MState} {L1 L2 : List (ℕ × ℂ)} (h1 : WAcc k n p Z y1 y2 L1)
    (h2 : WAcc k n p Z y2 y3 L2) : WAcc k n p Z y1 y3 (L1 ++ L2) :=
  ⟨fun j hj => by rw [h2.1 j hj, h1.1 j hj, List.map_append, List.sum_append, add_assoc],
    fun a ha => (h2.2 a ha).trans (h1.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.congr {p : ℤ} {Z : ℂ} {y1 y2 y1' y2' : MState} {L : List (ℕ × ℂ)} (h : WAcc k n p Z y1 y2 L)
    (e1 : y1'.core.mem = y1.core.mem) (e2 : y2'.core.mem = y2.core.mem) : WAcc k n p Z y1' y2' L :=
  ⟨fun j hj => by have := h.1 j hj; simp only [rdC, e1, e2] at this ⊢; exact this,
    fun a ha => by rw [e1, e2]; exact h.2 a ha⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma UCtx.congr {k n : ℕ} {p : ℤ} {t : ℝ} {s s' : MState} (h : UCtx k n p t s)
    (hp : ∀ q, (q < 400 ∨ q = 401 ∨ q = 402 ∨ q = 404 ∨ q = 405 ∨ q = 447) → s'.core.ptrs q = s.core.ptrs q)
    (hr1 : s'.core.regs 532 = s.core.regs 532) (hr2 : s'.core.regs 550 = s.core.regs 550)
    (hi : s'.intMem = s.intMem) : UCtx k n p t s' :=
  { p0 := (hp 0 (by norm_num)).trans h.p0, p10 := (hp 10 (by norm_num)).trans h.p10,
    p11 := (hp 11 (by norm_num)).trans h.p11, p12 := (hp 12 (by norm_num)).trans h.p12,
    p14 := (hp 14 (by norm_num)).trans h.p14, p18 := (hp 18 (by norm_num)).trans h.p18,
    p43 := (hp 43 (by norm_num)).trans h.p43, p45 := (hp 45 (by norm_num)).trans h.p45,
    p46 := (hp 46 (by norm_num)).trans h.p46, p47 := (hp 47 (by norm_num)).trans h.p47,
    p401 := (hp 401 (by norm_num)).trans h.p401, p402 := (hp 402 (by norm_num)).trans h.p402,
    p404 := (hp 404 (by norm_num)).trans h.p404, p405 := (hp 405 (by norm_num)).trans h.p405,
    p447 := (hp 447 (by norm_num)).trans h.p447, r532 := hr1.trans h.r532, r550 := hr2.trans h.r550,
    tab := hi ▸ h.tab, recs := hi ▸ h.recs, tabs := hi ▸ h.tabs, hp := h.hp }
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
theorem alg4Kc (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (g ε : ℝ) (hg : 0 < g) (hε : 0 < ε) (hεg : ε < g)
    (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam) (hloc : IsKLocal k lam) (hB1 : b1Norm lam ≤ g)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ApproxDegLe (ε / (100 * 16 ^ k)) lam d)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ ε / (C1K k * g * d))
    (el : Idx n k → ℂ) (ex : ℕ → Idx n k → ℂ)
    (hel : ‖el - expVec (c0K k / g) (toIdx lam)‖ ≤ θ)
    (hex : ∀ j < ⌈Real.logb 2 (g / ε)⌉₊,
        b1Norm (ext (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el) j)) ≤ 2 * g →
        ‖ex j - expVec (c0K k / g) (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el) j)‖ ≤ θ) :
    b1Norm (ext (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el)
          ⌈Real.logb 2 (g / ε)⌉₊) - lam) ≤ ε ∧
      ∀ Q, ‖ext (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el)
          ⌈Real.logb 2 (g / ε)⌉₊) Q - lam Q‖ ≤ ε := by
  have hc0 := c0K_pos k hk
  have hKK := KK_pos k
  have hCK := CK_nonneg k
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h16 : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
  have h256 : (1 : ℝ) ≤ 256 ^ k := one_le_pow₀ (by norm_num)
  set t : ℝ := c0K k / g with htdef
  have ht : 0 < t := by positivity
  have htg : t * g = c0K k := by rw [htdef]; field_simp
  set L : Idx n k → ℂ := toIdx lam with hLdef
  have hextL : ext L = lam := ext_toIdx lam hlam.1 hloc
  have hBL : b1Norm (ext L) ≤ g := by rw [hextL]; exact hB1
  
  have hc0a : c0K k ≤ 1 / (1000 * 16 ^ k * KK k) := (min_le_left _ _).trans (by
    have := KK_pos k; have := KK_le_KKq k
    exact one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hc0b : c0K k ≤ 1 / (36 * k) := min_le_right _ _
  have hc1 : 1000 * 16 ^ k * KK k * c0K k ≤ 1 := by
    rwa [le_div_iff₀ (by positivity), mul_comm] at hc0a
  have hc2 : 36 * k * c0K k ≤ 1 := by
    rwa [le_div_iff₀ (by positivity), mul_comm] at hc0b
  have htB : 18 * (k : ℝ) * t * (2 * g) ≤ 1 := by
    have : 18 * (k : ℝ) * t * (2 * g) = 36 * k * (t * g) := by ring
    rw [this, htg]; exact hc2
  have hθ1 : θ ≤ 1 := by
    refine hθ.trans ?_
    rw [div_le_one (by have := C1K_pos k hk; positivity)]
    have h1 := one_le_C1K k hk
    have : g ≤ C1K k * g * d := by
      have : 1 ≤ C1K k * d := by nlinarith
      nlinarith
    linarith
  set η : ℝ := ε / (192000 * 256 ^ k * d) with hηdef
  have hη : 0 < η := by positivity
  have hη' : η < ε / (96000 * 256 ^ k * d) := by
    rw [hηdef]
    apply div_lt_div_of_pos_left hε (by positivity)
    nlinarith
  have hCθ : 2 * CK k * θ / t ≤ η := by
    rw [div_le_iff₀ ht]
    have e1 : η * t = ε * c0K k / (192000 * 256 ^ k * d * g) := by
      rw [hηdef, htdef]; field_simp
    rw [e1, le_div_iff₀ (by positivity)]
    have h2 : θ * (C1K k * g * d) ≤ ε := by
      rwa [le_div_iff₀ (by have := C1K_pos k hk; positivity)] at hθ
    have h3 : C1K k * c0K k = 384000 * 256 ^ k * (CK k + 1) := by
      unfold C1K; field_simp
    have h4 : θ * (384000 * 256 ^ k * (CK k + 1) * g * d) ≤ ε * c0K k := by
      rw [← h3]
      have := mul_le_mul_of_nonneg_right h2 hc0.le
      linarith [show θ * (C1K k * c0K k * g * d) = θ * (C1K k * g * d) * c0K k by ring]
    have h5 : 0 ≤ θ * g * d := by positivity
    nlinarith
  
  refine alg4_abstract' n k hk g ε hg hε hεg lam hlam hloc hB1 d hd hdeg (FK n k t L)
    (t * g * KK k) (by positivity) ?_ ?_ η hη hη' _ ?_
  · rw [htg]; linarith
  · intro x hx
    have htg' : t * g ≤ 1 / KK k := by
      rw [htg]
      refine hc0a.trans ?_
      apply one_div_le_one_div_of_le hKK
      nlinarith
    exact cor53K' k hk n g t hg ht htg' L x hBL hx
  · intro j hj hxB
    set x := alg4Iter n k d g (fun j _ => FKhat n k t (ex j) el) j with hx
    have hexj := hex j hj hxB
    rw [← FKhat_exact t L x]
    refine (pi_norm_le_iff_of_nonneg hη.le).2 fun a => ?_
    simp only [Pi.sub_apply]
    unfold FKhat
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    refine le_trans ?_ hCθ
    apply div_le_div_of_nonneg_right _ ht.le
    have k1 := Khat_close hk t (2 * g) ht.le htB x hxB (ex j) θ hθ1 hexj a
    have k2 := Khat_close hk t (2 * g) ht.le htB L (by linarith) el θ hθ1 hel a
    have e2 : Khat n k (expVec t x) a - Khat n k (expVec t L) a -
        (Khat n k (ex j) a - Khat n k el a) =
        -(Khat n k (ex j) a - Khat n k (expVec t x) a) + (Khat n k el a - Khat n k (expVec t L) a) := by
      ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.add {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.mul {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.div {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
theorem _root_.solution :
    ∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (g ε : ℝ) (hg : 0 < g) (hε : 0 < ε) (hεg : ε < g)
    (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam) (hloc : IsKLocal k lam) (hB1 : b1Norm lam ≤ g)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ApproxDegLe (ε / (100 * 16 ^ k)) lam d)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ ε / (C1K k * g * d))
    (el : Idx n k → ℂ) (ex : ℕ → Idx n k → ℂ)
    (hel : ‖el - expVec (c0K k / g) (toIdx lam)‖ ≤ θ)
    (hex : ∀ j < ⌈Real.logb 2 (g / ε)⌉₊,
        b1Norm (ext (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el) j)) ≤ 2 * g →
        ‖ex j - expVec (c0K k / g) (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el) j)‖ ≤ θ),
    b1Norm (ext (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el)
          ⌈Real.logb 2 (g / ε)⌉₊) - lam) ≤ ε ∧
      ∀ Q, ‖ext (alg4Iter n k d g (fun j _ => FKhat n k (c0K k / g) (ex j) el)
          ⌈Real.logb 2 (g / ε)⌉₊) Q - lam Q‖ ≤ ε :=
  @LindbladStructLearn.Urs.alg4Kc
end LindbladStructLearn.Urs
