-- Prove2me | solution 1 for LindbladStructLearn.Mach.U.level_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:07.269501+00:00
-- url     : https://prove2.me/submissions/62fca053-062d-4c29-9863-cfe9d2c2384d

import Mathlib
import Definitions.hex_29.hex_b2.Def_LindbladStructLearn_adjTermCoeff
import Definitions.hex_55.hex_39.Def_LindbladStructLearn_adjTermPauli
import Definitions.hex_f9.hex_c1.Def_LindbladStructLearn_Admissible
import Definitions.hex_5e.hex_0a.Def_LindbladStructLearn_alg1Input
import Definitions.hex_3a.hex_46.Def_LindbladStructLearn_Alg1Learner
import Definitions.hex_3b.hex_85.Def_LindbladStructLearn_alg1Sample
import Definitions.hex_e7.hex_6e.Def_LindbladStructLearn_alg2Law
import Definitions.hex_1f.hex_70.Def_LindbladStructLearn_alg2Rounds
import Definitions.hex_50.hex_ab.Def_LindbladStructLearn_alg2Step
import Definitions.hex_a9.hex_2e.Def_LindbladStructLearn_alg2Weight
import Definitions.hex_f8.hex_31.Def_LindbladStructLearn_alg3Law
import Definitions.hex_0b.hex_f5.Def_LindbladStructLearn_alg4Iter
import Definitions.hex_ae.hex_1d.Def_LindbladStructLearn_Amat
import Definitions.hex_83.hex_eb.Def_LindbladStructLearn_ApproxDegLe
import Definitions.hex_d9.hex_a9.Def_LindbladStructLearn_b1Norm
import Definitions.hex_e7.hex_81.Def_LindbladStructLearn_boolChar
import Definitions.hex_ef.hex_de.Def_LindbladStructLearn_bornAmp
import Definitions.hex_28.hex_df.Def_LindbladStructLearn_branches
import Definitions.hex_1d.hex_a7.Def_LindbladStructLearn_chi
import Definitions.hex_77.hex_23.Def_LindbladStructLearn_confuses
import Definitions.hex_b4.hex_01.Def_LindbladStructLearn_coreProgram
import Definitions.hex_22.hex_fb.Def_LindbladStructLearn_decode
import Definitions.hex_dc.hex_46.Def_LindbladStructLearn_decodeLindblad
import Definitions.hex_da.hex_27.Def_LindbladStructLearn_deg
import Definitions.hex_5e.hex_73.Def_LindbladStructLearn_Eell
import Definitions.hex_a4.hex_e8.Def_LindbladStructLearn_eigenProj
import Definitions.hex_1b.hex_53.Def_LindbladStructLearn_Etrunc
import Definitions.hex_89.hex_c1.Def_LindbladStructLearn_expVec
import Definitions.hex_36.hex_da.Def_LindbladStructLearn_ext
import Definitions.hex_a0.hex_67.Def_LindbladStructLearn_FinDist_bind
import Definitions.hex_91.hex_40.Def_LindbladStructLearn_FinDist_expect
import Definitions.hex_40.hex_3c.Def_LindbladStructLearn_FinDist
import Definitions.hex_77.hex_5c.Def_LindbladStructLearn_FinDist_uniform
import Definitions.hex_f9.hex_d0.Def_LindbladStructLearn_Fvec
import Definitions.hex_c2.hex_c9.Def_LindbladStructLearn_goalInput
import Definitions.hex_ef.hex_86.Def_LindbladStructLearn_Halted
import Definitions.hex_45.hex_10.Def_LindbladStructLearn_Idx
import Definitions.hex_7b.hex_00.Def_LindbladStructLearn_initState
import Definitions.hex_7e.hex_6c.Def_LindbladStructLearn_Instr
import Definitions.hex_d5.hex_51.Def_LindbladStructLearn_IsChannel
import Definitions.hex_7e.hex_ca.Def_LindbladStructLearn_IsKLocal
import Definitions.hex_68.hex_1d.Def_LindbladStructLearn_IsLindbladParams
import Definitions.hex_2a.hex_67.Def_LindbladStructLearn_letterMul
import Definitions.hex_1a.hex_35.Def_LindbladStructLearn_letterPhase
import Definitions.hex_a5.hex_7b.Def_LindbladStructLearn_lindbladAdj
import Definitions.hex_de.hex_0e.Def_LindbladStructLearn_lindbladSuper
import Definitions.hex_32.hex_65.Def_LindbladStructLearn_locFourier
import Definitions.hex_54.hex_e8.Def_LindbladStructLearn_mass
import Definitions.hex_3c.hex_7d.Def_LindbladStructLearn_MState
import Definitions.hex_17.hex_f1.Def_LindbladStructLearn_ntr
import Definitions.hex_54.hex_11.Def_LindbladStructLearn_oneEigenProj
import Definitions.hex_7c.hex_c8.Def_LindbladStructLearn_pairSupport
import Definitions.hex_ac.hex_97.Def_LindbladStructLearn_pauliAvg
import Definitions.hex_0c.hex_e0.Def_LindbladStructLearn_pauliPhase
import Definitions.hex_b8.hex_b3.Def_LindbladStructLearn_pauliProd
import Definitions.hex_59.hex_91.Def_LindbladStructLearn_paulisOn
import Definitions.hex_6f.hex_b4.Def_LindbladStructLearn_Program
import Definitions.hex_05.hex_2b.Def_LindbladStructLearn_Reach
import Definitions.hex_53.hex_79.Def_LindbladStructLearn_recordPair
import Definitions.hex_6a.hex_c6.Def_LindbladStructLearn_restrict
import Definitions.hex_52.hex_3c.Def_LindbladStructLearn_roundVec
import Definitions.hex_2d.hex_da.Def_LindbladStructLearn_Supplement_HamiltonianF
import Definitions.hex_a0.hex_9c.Def_LindbladStructLearn_Supplement_HamiltonianModel
import Definitions.hex_e2.hex_13.Def_LindbladStructLearn_Supplement_Learner
import Definitions.hex_ec.hex_cc.Def_LindbladStructLearn_Supplement_Session
import Definitions.hex_66.hex_9e.Def_LindbladStructLearn_toIdx
import Definitions.hex_0b.hex_93.Def_LindbladStructLearn_Vmat
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model
import Definitions.hex_3e.hex_e8.Def_LindbladTolerant_Testing_matrix_model
import Definitions.hex_49.hex_66.Def_LindbladTolerant_Testing_protocols
import Definitions.hex_fd.hex_07.Def_LindbladTolerant_Testing_quantum_instruments
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Theorems.hex_96.hex_62.Thm_LindbladStructLearn_Mach_A1_tail

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.trans {m1 m2 : ℕ} {s1 s2 s3 : MState} (h1 : DetRun P m1 s1 s2)
    (h2 : DetRun P m2 s2 s3) : DetRun P (m1 + m2) s1 s3 := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  refine ⟨fun i hi => ?_, ?_⟩
  · by_cases hi1 : i < m1
    · exact h1a i hi1
    · have := h2a (i - m1) (by omega)
      rw [← h1b, ← Function.iterate_add_apply, show i - m1 + m1 = i by omega] at this
      exact this
  · rw [add_comm, Function.iterate_add_apply, h1b, h2b]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_work {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).work = s.work + 1 := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_output {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).output = s.output := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma dstep_durations {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins) :
    (dstep P s).durations = s.durations := by
  unfold dstep; rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma iter_props (s : MState) (m : ℕ)
    (h1 : ∀ i < m, ((dstep P)^[i] s).output = none ∧
      ∃ ins, P[((dstep P)^[i] s).core.pc]? = some ins ∧ IsDet ins) :
    ((dstep P)^[m] s).work = s.work + m ∧ ((dstep P)^[m] s).durations = s.durations ∧
      ((dstep P)^[m] s).output = s.output := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ha, hb, hc⟩ := ih (fun i hi => h1 i (by omega))
    obtain ⟨_, ins, hpc, hdet⟩ := h1 m (by omega)
    rw [Function.iterate_succ_apply', dstep_work hpc hdet, dstep_durations hpc hdet,
      dstep_output hpc hdet, ha, hb, hc]
    exact ⟨by ring, rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.work {m : ℕ} {s s' : MState} (h : DetRun P m s s') : s'.work = s.work + m := by
  rw [← h.2]; exact (iter_props s m h.1).1
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.durations {m : ℕ} {s s' : MState} (h : DetRun P m s s') :
    s'.durations = s.durations := by
  rw [← h.2]; exact (iter_props s m h.1).2.1
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.output {m : ℕ} {s s' : MState} (h : DetRun P m s s') :
    s'.output = s.output := by
  rw [← h.2]; exact (iter_props s m h.1).2.2
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_pc (s : MState) (a : ℕ) : (setpc s a).core.pc = a := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_ptrs (s : MState) (a : ℕ) : (setpc s a).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma setpc_output (s : MState) (a : ℕ) : (setpc s a).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma ains_output (i : Instr) (s : MState) : (ains i s).output = s.output := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> rfl
  all_goals rfl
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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec.output {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) : s'.output = s.output := by
  induction h with
  | ins i s _ => exact ains_output i s
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec.work {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) : s'.work = s.work + m := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]; ring
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; simp only [tick] at ih1 ⊢; rw [ih1]; ring
  | iteT _ _ ih => rw [ih]; simp only [tick]; ring
  | iteF _ _ ih => simp only [tick]; rw [ih]; simp only [tick]; ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec.durations {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) :
    s'.durations = s.durations := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma cset_output (s : MState) (d : ℕ) (c : ℤ) : (cset s d c).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_output (s : MState) : (tick s).output = s.output := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma ains_output' (i : Instr) (s : MState) : (ains i s).output = s.output := ains_output i s
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Same.trans {s t u : MState} (h1 : Same s t) (h2 : Same t u) : Same s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Same.tick {s t : MState} (h : Same s t) : Same s (tick t) := h
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_core (s : MState) : (tick s).core = s.core := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_intMem (s : MState) : (tick s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_work (s : MState) : (tick s).work = s.work + 1 := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma tick_durations (s : MState) : (tick s).durations = s.durations := rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.trans {s t u : MState} {S : Finset ℕ} (h1 : RegFix s t S) (h2 : RegFix t u S) : RegFix s u S :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    fun q hq => (h2.2.2.2 q hq).trans (h1.2.2.2 q hq)⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.tick {s t : MState} {S : Finset ℕ} (h : RegFix s t S) : RegFix s (tick t) S := h
end LindbladStructLearn.Mach.A1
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
lemma mem_paulisOn_restrict (S : Finset (Fin n)) (A : Pauli n) : restrict S A ∈ paulisOn S := by
  simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and]
  exact restrict_support_sub S A
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliProd_mem (S : Finset (Fin n)) (P Q : Pauli n) (hP : support P ⊆ S) (hQ : support Q ⊆ S) :
    support (pauliProd P Q) ⊆ S := by
  intro i hi
  rw [mem_support_iff] at hi
  by_contra h
  apply hi
  have h1 := (not_mem_support_iff P i).1 (fun x => h (hP x))
  have h2 := (not_mem_support_iff Q i).1 (fun x => h (hQ x))
  simp [pauliProd, h1, h2, letterMul_self]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec2.output {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) : s'.output = s.output := by
  induction h with
  | ins i s _ => exact ains_output i s
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | iteRT _ _ ih => exact ih
  | iteRF _ _ ih => exact ih
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec2.work {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) : s'.work = s.work + m := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]; ring
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; simp only [tick] at ih1 ⊢; rw [ih1]; ring
  | iteT _ _ ih => rw [ih]; simp only [tick]; ring
  | iteF _ _ ih => simp only [tick]; rw [ih]; simp only [tick]; ring
  | iteRT _ _ ih => rw [ih]; simp only [tick]; ring
  | iteRF _ _ ih => simp only [tick]; rw [ih]; simp only [tick]; ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Exec2.durations {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) :
    s'.durations = s.durations := by
  induction h with
  | ins i s hp =>
    rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
    · rcases ins <;> first | rfl | exact absurd hp id
    all_goals first | rfl | exact absurd hp id
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | loopDone _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2]; exact ih1
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | iteRT _ _ ih => exact ih
  | iteRF _ _ ih => exact ih
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pset (q : ℕ) (c : ℤ) : ains (.core (.pset q c)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q c, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pcopy (q q' : ℕ) : ains (.core (.pcopy q q')) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q'), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pinc (q : ℕ) : ains (.core (.pinc q)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q + 1), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_pdec (q : ℕ) : ains (.core (.pdec q)) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs q (s.core.ptrs q - 1), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_padd (d a b : ℕ) : ains (.pointerAdd d a b) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.core.ptrs a + s.core.ptrs b), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_psub (d a b : ℕ) : ains (.pointerSub d a b) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.core.ptrs a - s.core.ptrs b), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_iload (d a : ℕ) : ains (.integerLoad d a) s =
    ⟨⟨s.core.pc, s.core.regs, Function.update s.core.ptrs d (s.intMem (s.core.ptrs a)), s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_load (d q : ℕ) : ains (.core (.load d q)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.mem (s.core.ptrs q)), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_store (q i : ℕ) : ains (.core (.store q i)) s =
    ⟨⟨s.core.pc, s.core.regs, s.core.ptrs, Function.update s.core.mem (s.core.ptrs q) (s.core.regs i)⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_const (d : ℕ) (c : ℝ) : ains (.core (.const d c)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d c, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_add (d a b : ℕ) : ains (.core (.add d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a + s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_sub (d a b : ℕ) : ains (.core (.sub d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a - s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_mul (d a b : ℕ) : ains (.core (.mul d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a * s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_div (d a b : ℕ) : ains (.core (.div d a b)) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.regs a / s.core.regs b), s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma ains_istore (a b : ℕ) : ains (.integerStore a b) s =
    ⟨s.core, Function.update s.intMem (s.core.ptrs a) (s.core.ptrs b), s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable (s : MState)
@[simp] lemma tick_eq : tick s = ⟨s.core, s.intMem, s.output, s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
@[simp] lemma ains_p2r (s : MState) (d a : ℕ) : ains (.pointerReal d a) s =
    ⟨⟨s.core.pc, Function.update s.core.regs d (s.core.ptrs a : ℝ), s.core.ptrs, s.core.mem⟩, s.intMem, s.output,
      s.durations, s.work + 1⟩ := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c2 : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R c2) : Runs (.seq a b) s R (c1 + c2) := by
  obtain ⟨s1, m1, he1, hm1, hq1⟩ := ha
  obtain ⟨s2, m2, he2, hm2, hq2⟩ := hb s1 hq1
  exact ⟨s2, m1 + m2, Exec2.seq he1 he2, by omega, hq2⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.output {st : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ} (h : Runs st s Q c) :
    Runs st s (fun s' => Q s' ∧ s'.output = s.output ∧ s'.durations = s.durations ∧
      s.work ≤ s'.work ∧ s'.work ≤ s.work + c) c := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm, hq, he.output, he.durations, by rw [he.work]; omega, by rw [he.work]; omega⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} (h : Q (ains i s)) :
    Runs (.ins i) s Q 1 := ⟨ains i s, 1, Exec2.ins i s hp, le_rfl, h⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_intMem (s : MState) : (tick s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_durations (s : MState) : (tick s).durations = s.durations := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.tick {s t : MState} {S : Set ℕ} (h : FrP s t S) : FrP s (Mach.tick t) S :=
  ⟨h.intMem, h.mem, h.regs, h.ptrs, h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.trans {s t u : MState} {S : Set ℕ} (h1 : FrP s t S) (h2 : FrP t u S) : FrP s u S :=
  ⟨h2.intMem.trans h1.intMem, h2.mem.trans h1.mem, h2.regs.trans h1.regs,
    fun q hq => (h2.ptrs q hq).trans (h1.ptrs q hq), h2.output.trans h1.output, h2.durations.trans h1.durations⟩
end LindbladStructLearn.Mach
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
lemma support_adjTermPauli (b : Pauli n × Pauli n) (Q : Pauli n) :
    support (adjTermPauli b Q) ⊆ support Q ∪ pairSupport b := by
  intro i hi
  have h1 := support_pauliProd _ _ hi
  rw [Finset.mem_union] at h1 ⊢
  rcases h1 with h1 | h1
  · have h2 := support_pauliProd _ _ h1
    rw [Finset.mem_union] at h2
    rcases h2 with h2 | h2
    · right; exact Finset.mem_union_right _ h2
    · left; exact h2
  · right; exact Finset.mem_union_left _ h1
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma norm_pauliPhase (P Q : Pauli n) : ‖pauliPhase P Q‖ = 1 := by
  rw [pauliPhase, norm_prod]; simp [norm_letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma norm_adjTermCoeff (b : Pauli n × Pauli n) (Q : Pauli n) : ‖adjTermCoeff b Q‖ ≤ 2 := by
  unfold adjTermCoeff
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pauliPhase, norm_pauliPhase]
  have : ‖pauliPhase b.2 b.1 * pauliPhase (pauliProd b.2 b.1) Q +
      pauliPhase Q b.2 * pauliPhase (pauliProd Q b.2) b.1‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    simp only [norm_pauliPhase]; norm_num
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12]
  linarith
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma norm_ntr_pauli (Q R : Pauli n) : ‖ntr (pauliMatrix Q * pauliMatrix R)‖ ≤ 1 := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul, ntr_tens, norm_prod]
  apply Finset.prod_le_one (fun i _ => norm_nonneg _)
  intro i _
  rw [trace_onePauli_mul]
  split_ifs <;> norm_num
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma newSites_nodup (L : List (Fin n)) (b : Idx n k) : (newSites L b).Nodup :=
  (Finset.sort_nodup _ _).filter _
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma newSites_length (L : List (Fin n)) (b : Idx n k) : (newSites L b).length ≤ (pairSupport b.1).card :=
  (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma stepR_good (x : Idx n k → ℂ) (D : Tables n k) (σ : ℂ × Pauli n × List (Fin n))
    (ω : ℕ × ℕ × ℕ × ℕ) (h : GoodSt σ) (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) :
    GoodSt (stepR x D σ ω) ∧ (stepR x D σ ω).2.2.length ≤ σ.2.2.length + k := by
  obtain ⟨c, Q, L⟩ := σ
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hl : ¬ L.length = 0 := by simpa using h1
  unfold stepR
  simp only [hl, dif_neg, not_false_eq_true]
  rcases pickTerm D _ ω.2.1 ω.2.2.1 ω.2.2.2 with _ | u
  · exact ⟨⟨h1, h2, h3⟩, by simp⟩
  · simp only
    set b := D.e (L.get ⟨(ω.1 % 2 ^ D.bsel L.length) % L.length, _⟩) u
    refine ⟨⟨by simp [h1], ?_, ?_⟩, ?_⟩
    · refine List.Nodup.append h2 (newSites_nodup L b) ?_
      intro a ha hb'
      simp [newSites] at hb'
      exact hb'.2 ha
    · intro i hi
      have := support_adjTermPauli b.1 Q hi
      rw [List.toFinset_append, Finset.mem_union]
      rcases Finset.mem_union.1 this with h | h
      · exact Or.inl (h3 h)
      · by_cases hiL : i ∈ L
        · exact Or.inl (List.mem_toFinset.2 hiL)
        · right; rw [List.mem_toFinset]; simp [newSites, h, hiL]
    · rw [List.length_append]
      have := (newSites_length L b).trans (hk b)
      omega
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma siteCnt_ge (b len pos : ℕ) (hpos : pos < len) (hb : 8 * len ≤ 2 ^ b) :
    (3 / 4 : ℝ) * (2 ^ b / len) ≤ siteCnt b len pos := by
  classical
  have hlen : 0 < len := by omega
  -- injection q ↦ pos + len q from range (2^b / len - 1)
  have hinj : (Finset.range (2 ^ b / len - 1)).card ≤ siteCnt b len pos := by
    unfold siteCnt
    apply Finset.card_le_card_of_injOn (fun q => pos + len * q)
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_range] at hq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpos]⟩
      have h1 : len * (q + 1) ≤ len * (2 ^ b / len) := Nat.mul_le_mul_left _ (by omega)
      have h2 : len * (2 ^ b / len) ≤ 2 ^ b := Nat.mul_div_le _ _
      nlinarith
    · intro q _ q' _ h
      simp only at h
      have := Nat.eq_of_mul_eq_mul_left hlen (by omega : len * q = len * q')
      exact this
  rw [Finset.card_range] at hinj
  have hd : (2 ^ b : ℝ) / len - 1 ≤ ((2 ^ b / len : ℕ) : ℝ) := by
    have := Nat.div_add_mod (2 ^ b) len
    have hm : (2 ^ b) % len < len := Nat.mod_lt _ hlen
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    have : ((2 ^ b : ℕ) : ℝ) = len * ((2 ^ b / len : ℕ) : ℝ) + ((2 ^ b % len : ℕ) : ℝ) := by
      exact_mod_cast this.symm
    push_cast at this
    have hm' : ((2 ^ b % len : ℕ) : ℝ) < len := by exact_mod_cast hm
    nlinarith
  have h8 : (8 : ℝ) ≤ 2 ^ b / len := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast hb
  have hge4 : 4 ≤ 2 ^ b / len := by
    rw [Nat.le_div_iff_mul_le hlen]; linarith
  have : ((2 ^ b / len - 1 : ℕ) : ℝ) = ((2 ^ b / len : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hc : ((2 ^ b / len - 1 : ℕ) : ℝ) ≤ siteCnt b len pos := by exact_mod_cast hinj
  rw [this] at hc
  nlinarith
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma pickTerm_lt (D : Tables n k) (j : Fin n) (m c u' u : ℕ)
    (hcell : ∀ c u, D.cell j c = some u → u < D.N j) (h : pickTerm D j m c u' = some u) : u < D.N j := by
  unfold pickTerm at h
  split_ifs at h with h1 h2
  · simp at h; omega
  · exact hcell c u h
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma piSite_ge (D : Tables n k) (len pos : ℕ) (hpos : pos < len) (hb : 8 * len ≤ 2 ^ D.bsel len) :
    3 / (4 * len) ≤ piSite D len pos := by
  have hlen : (0 : ℝ) < len := by exact_mod_cast (show 0 < len by omega)
  have h := siteCnt_ge (D.bsel len) len pos hpos hb
  unfold piSite
  rw [le_div_iff₀ (by positivity)]
  calc (3 : ℝ) / (4 * (len : ℝ)) * 2 ^ D.bsel len = 3 / 4 * ((2 : ℝ) ^ D.bsel len / len) := by
        field_simp
    _ ≤ _ := h
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma step_norm (x : Idx n k → ℂ) (D : Tables n k) (K1 : ℝ) (hK : 0 ≤ K1)
    (hq : ∀ j u, u < D.N j → ‖x (D.e j u)‖ ≤ K1 * pTerm D j u)
    (hcell : ∀ j c u, D.cell j c = some u → u < D.N j)
    (hmem : ∀ j u, u < D.N j → j ∈ pairSupport (D.e j u).1)
    (σ : ℂ × Pauli n × List (Fin n)) (ω : ℕ × ℕ × ℕ × ℕ) (hL : σ.2.2 ≠ [])
    (hb : 8 * σ.2.2.length ≤ 2 ^ D.bsel σ.2.2.length) :
    ‖(stepR x D σ ω).1‖ ≤ ‖σ.1‖ * (8 / 3 * K1 * σ.2.2.length) := by
  obtain ⟨c, Q, L⟩ := σ
  simp only at hL hb ⊢
  have hl : ¬ L.length = 0 := by simpa using hL
  have hlpos : (0 : ℝ) < L.length := by exact_mod_cast Nat.pos_of_ne_zero hl
  unfold stepR
  simp only [hl, dif_neg, not_false_eq_true]
  set pos := (ω.1 % 2 ^ D.bsel L.length) % L.length
  have hpos : pos < L.length := Nat.mod_lt _ (Nat.pos_of_ne_zero hl)
  set j := L.get ⟨pos, hpos⟩
  rcases hpk : pickTerm D j ω.2.1 ω.2.2.1 ω.2.2.2 with _ | u
  · simp only [norm_zero]; positivity
  · simp only
    have hu := pickTerm_lt D j _ _ _ u (hcell j) hpk
    set b := D.e j u
    have hps := piSite_ge D L.length pos hpos hb
    have hpt : 0 < pTerm D j u := by unfold pTerm; rw [if_pos hu]; positivity
    have hpsp : 0 < piSite D L.length pos := lt_of_lt_of_le (by positivity) hps
    have hcard : (1 : ℝ) ≤ (L.toFinset ∩ pairSupport b.1).card := by
      have : 0 < (L.toFinset ∩ pairSupport b.1).card :=
        Finset.card_pos.2 ⟨j, Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.get_mem _ _), hmem j u hu⟩⟩
      exact_mod_cast this
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (by positivity)]
    have hadj := norm_adjTermCoeff b.1 Q
    have hx := hq j u hu
    have key : 1 / (piSite D L.length pos * pTerm D j u * (L.toFinset ∩ pairSupport b.1).card) *
        ‖x b‖ * ‖adjTermCoeff b.1 Q‖ ≤ 8 / 3 * K1 * L.length := by
      have e1 : 1 / (piSite D L.length pos * pTerm D j u * (L.toFinset ∩ pairSupport b.1).card) * ‖x b‖ ≤
          K1 / piSite D L.length pos := by
        have hpp : 0 < piSite D L.length pos * pTerm D j u := mul_pos hpsp hpt
        calc 1 / (piSite D L.length pos * pTerm D j u * (L.toFinset ∩ pairSupport b.1).card) * ‖x b‖
            ≤ 1 / (piSite D L.length pos * pTerm D j u) * ‖x b‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              apply one_div_le_one_div_of_le hpp
              nlinarith
          _ ≤ 1 / (piSite D L.length pos * pTerm D j u) * (K1 * pTerm D j u) :=
              mul_le_mul_of_nonneg_left hx (by positivity)
          _ = K1 / piSite D L.length pos := by field_simp
      have e2 : K1 / piSite D L.length pos ≤ K1 * (4 * L.length / 3) := by
        rw [div_le_iff₀ hpsp]
        have : 1 ≤ 4 * L.length / 3 * piSite D L.length pos := by
          calc (1 : ℝ) = 4 * L.length / 3 * (3 / (4 * L.length)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hps (by positivity)
        nlinarith
      calc _ ≤ K1 / piSite D L.length pos * 2 :=
            mul_le_mul e1 hadj (norm_nonneg _) (by positivity)
        _ ≤ K1 * (4 * L.length / 3) * 2 := mul_le_mul_of_nonneg_right e2 (by norm_num)
        _ = 8 / 3 * K1 * L.length := by ring
    calc ‖c‖ * (1 / (piSite D L.length pos * pTerm D j u * ↑(L.toFinset ∩ pairSupport b.1).card)) * ‖x b‖ *
          ‖adjTermCoeff b.1 Q‖ = ‖c‖ * (1 / (piSite D L.length pos * pTerm D j u *
            ↑(L.toFinset ∩ pairSupport b.1).card) * ‖x b‖ * ‖adjTermCoeff b.1 Q‖) := by ring
      _ ≤ ‖c‖ * (8 / 3 * K1 * L.length) := mul_le_mul_of_nonneg_left key (norm_nonneg _)
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.R
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma path_norm (x : Idx n k → ℂ) (D : Tables n k) (Lmax : ℕ) (hT : TabOK D Lmax)
    (hb8 : ∀ len, 0 < len → len ≤ Lmax → 8 * len ≤ 2 ^ D.bsel len)
    (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) (K1 : ℝ) (hK : 0 ≤ K1)
    (hq : ∀ j u, u < D.N j → ‖x (D.e j u)‖ ≤ K1 * pTerm D j u) :
    ∀ (ℓ : ℕ) (ω : List (ℕ × ℕ × ℕ × ℕ)) (σ : ℂ × Pauli n × List (Fin n)), ℓ ≤ ω.length → GoodSt σ →
      σ.2.2.length + k * ℓ ≤ Lmax →
      ‖(pathL x D ℓ ω σ).1‖ ≤ ‖σ.1‖ * ∏ s ∈ Finset.range ℓ, (8 / 3 * K1 * (σ.2.2.length + k * s)) := by
  intro ℓ
  induction ℓ with
  | zero => intro ω σ _ _ _; simp [pathL]
  | succ ℓ ih =>
    intro ω σ hω hg hlen
    obtain ⟨a, ω', rfl⟩ : ∃ a ω', ω = a :: ω' := by
      cases ω with
      | nil => simp at hω
      | cons a ω' => exact ⟨a, ω', rfl⟩
    have hpath : pathL x D (ℓ + 1) (a :: ω') σ = pathL x D ℓ ω' (stepR x D σ a) := by
      simp [pathL]
    rw [hpath]
    obtain ⟨g1, g2⟩ := stepR_good x D σ a hg hk
    have hlp : 0 < σ.2.2.length := List.length_pos_of_ne_nil hg.1
    have hs := step_norm x D K1 hK hq hT.cell_lt hT.mem σ a hg.1 (hb8 _ hlp (by nlinarith))
    have hlen' : (stepR x D σ a).2.2.length + k * ℓ ≤ Lmax := by nlinarith
    have := ih ω' (stepR x D σ a) (by simp at hω; omega) g1 hlen'
    refine this.trans ?_
    rw [Finset.prod_range_succ']
    have hprod : ∏ s ∈ Finset.range ℓ, (8 / 3 * K1 * ((stepR x D σ a).2.2.length + k * s : ℝ)) ≤
        ∏ s ∈ Finset.range ℓ, (8 / 3 * K1 * (σ.2.2.length + k * (s + 1) : ℝ)) := by
      apply Finset.prod_le_prod (fun s _ => by positivity)
      intro s _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : ((stepR x D σ a).2.2.length : ℝ) ≤ σ.2.2.length + k := by exact_mod_cast g2
      nlinarith
    calc ‖(stepR x D σ a).1‖ * ∏ s ∈ Finset.range ℓ, (8 / 3 * K1 * ((stepR x D σ a).2.2.length + k * s : ℝ))
        ≤ (‖σ.1‖ * (8 / 3 * K1 * σ.2.2.length)) *
            ∏ s ∈ Finset.range ℓ, (8 / 3 * K1 * (σ.2.2.length + k * (s + 1) : ℝ)) :=
          mul_le_mul hs hprod (Finset.prod_nonneg fun s _ => by positivity) (by positivity)
      _ = _ := by push_cast; ring
end LindbladStructLearn.Mach.R
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt newSites_nodup newSites_length c0 Q0 sitesL)
variable {n k : ℕ}
lemma stepR_good (x : Idx n k → ℂ) (D : Tables n k) (s : ℕ) (σ : ℂ × Pauli n × List (Fin n))
    (ω : ℕ × ℕ × ℕ × ℕ) (h : GoodSt σ) (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) :
    GoodSt (stepR x D s σ ω) ∧ (stepR x D s σ ω).2.2.length ≤ σ.2.2.length + k := by
  obtain ⟨c, Q, L⟩ := σ
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hl : ¬ L.length = 0 := by simpa using h1
  unfold stepR
  simp only [hl, dif_neg, not_false_eq_true]
  rcases pickTerm D _ ω.2.1 ω.2.2.1 ω.2.2.2 with _ | u
  · exact ⟨⟨h1, h2, h3⟩, by simp⟩
  · simp only
    set b := D.e (L.get ⟨ω.1 % L.length, _⟩) u
    refine ⟨⟨by simp [h1], ?_, ?_⟩, ?_⟩
    · refine List.Nodup.append h2 (newSites_nodup L b) ?_
      intro a ha hb'
      simp [newSites] at hb'
      exact hb'.2 ha
    · intro i hi
      have := support_adjTermPauli b.1 Q hi
      rw [List.toFinset_append, Finset.mem_union]
      rcases Finset.mem_union.1 this with h | h
      · exact Or.inl (h3 h)
      · by_cases hiL : i ∈ L
        · exact Or.inl (List.mem_toFinset.2 hiL)
        · right; rw [List.mem_toFinset]; simp [newSites, h, hiL]
    · rw [List.length_append]
      have := (newSites_length L b).trans (hk b)
      omega
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt newSites_nodup newSites_length c0 Q0 sitesL)
variable {n k : ℕ}
lemma pickTerm_lt (D : Tables n k) (j : Fin n) (m c u' u : ℕ)
    (hcell : ∀ c u, D.cell j c = some u → u < D.N j) (h : pickTerm D j m c u' = some u) : u < D.N j := by
  unfold pickTerm at h
  split_ifs at h with h1 h2
  · simp at h; omega
  · exact hcell _ u h
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt newSites_nodup newSites_length c0 Q0 sitesL)
variable {n k : ℕ}
lemma piSite_ge (D : Tables n k) (s len pos : ℕ) (hpos : pos < len) (hb : 8 * len ≤ 2 ^ D.bs s) :
    3 / (4 * len) ≤ piSite D s len pos := by
  have hlen : (0 : ℝ) < len := by exact_mod_cast (show 0 < len by omega)
  have h := R.siteCnt_ge (D.bs s) len pos hpos hb
  unfold piSite
  rw [le_div_iff₀ (by positivity)]
  calc (3 : ℝ) / (4 * (len : ℝ)) * 2 ^ D.bs s = 3 / 4 * ((2 : ℝ) ^ D.bs s / len) := by
        field_simp
    _ ≤ _ := h
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt newSites_nodup newSites_length c0 Q0 sitesL)
variable {n k : ℕ}
lemma step_norm (x : Idx n k → ℂ) (D : Tables n k) (s : ℕ) (K1 : ℝ) (hK : 0 ≤ K1)
    (hq : ∀ j u, u < D.N j → ‖x (D.e j u)‖ ≤ K1 * pTerm D j u)
    (hcell : ∀ j c u, D.cell j c = some u → u < D.N j)
    (hmem : ∀ j u, u < D.N j → j ∈ pairSupport (D.e j u).1)
    (σ : ℂ × Pauli n × List (Fin n)) (ω : ℕ × ℕ × ℕ × ℕ) (hL : σ.2.2 ≠ [])
    (hb : 8 * σ.2.2.length ≤ 2 ^ D.bs s) :
    ‖(stepR x D s σ ω).1‖ ≤ ‖σ.1‖ * (8 / 3 * K1 * σ.2.2.length) := by
  obtain ⟨c, Q, L⟩ := σ
  simp only at hL hb ⊢
  have hl : ¬ L.length = 0 := by simpa using hL
  have hlpos : (0 : ℝ) < L.length := by exact_mod_cast Nat.pos_of_ne_zero hl
  unfold stepR
  simp only [hl, dif_neg, not_false_eq_true]
  set pos := ω.1 % L.length
  have hpos : pos < L.length := Nat.mod_lt _ (Nat.pos_of_ne_zero hl)
  set j := L.get ⟨pos, hpos⟩
  rcases hpk : pickTerm D j ω.2.1 ω.2.2.1 ω.2.2.2 with _ | u
  · simp only [norm_zero]; positivity
  · simp only
    have hu := pickTerm_lt D j _ _ _ u (hcell j) hpk
    set b := D.e j u
    have hps := piSite_ge D s L.length pos hpos hb
    have hpt : 0 < pTerm D j u := by unfold pTerm; rw [if_pos hu]; positivity
    have hpsp : 0 < piSite D s L.length pos := lt_of_lt_of_le (by positivity) hps
    have hcard : (1 : ℝ) ≤ (L.toFinset ∩ pairSupport b.1).card := by
      have : 0 < (L.toFinset ∩ pairSupport b.1).card :=
        Finset.card_pos.2 ⟨j, Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.get_mem _ _), hmem j u hu⟩⟩
      exact_mod_cast this
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (by positivity)]
    have hadj := norm_adjTermCoeff b.1 Q
    have hx := hq j u hu
    have key : 1 / (piSite D s L.length pos * pTerm D j u * (L.toFinset ∩ pairSupport b.1).card) *
        ‖x b‖ * ‖adjTermCoeff b.1 Q‖ ≤ 8 / 3 * K1 * L.length := by
      have e1 : 1 / (piSite D s L.length pos * pTerm D j u * (L.toFinset ∩ pairSupport b.1).card) * ‖x b‖ ≤
          K1 / piSite D s L.length pos := by
        have hpp : 0 < piSite D s L.length pos * pTerm D j u := mul_pos hpsp hpt
        calc 1 / (piSite D s L.length pos * pTerm D j u * (L.toFinset ∩ pairSupport b.1).card) * ‖x b‖
            ≤ 1 / (piSite D s L.length pos * pTerm D j u) * ‖x b‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              apply one_div_le_one_div_of_le hpp
              nlinarith
          _ ≤ 1 / (piSite D s L.length pos * pTerm D j u) * (K1 * pTerm D j u) :=
              mul_le_mul_of_nonneg_left hx (by positivity)
          _ = K1 / piSite D s L.length pos := by field_simp
      have e2 : K1 / piSite D s L.length pos ≤ K1 * (4 * L.length / 3) := by
        rw [div_le_iff₀ hpsp]
        have : 1 ≤ 4 * L.length / 3 * piSite D s L.length pos := by
          calc (1 : ℝ) = 4 * L.length / 3 * (3 / (4 * L.length)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hps (by positivity)
        nlinarith
      calc _ ≤ K1 / piSite D s L.length pos * 2 :=
            mul_le_mul e1 hadj (norm_nonneg _) (by positivity)
        _ ≤ K1 * (4 * L.length / 3) * 2 := mul_le_mul_of_nonneg_right e2 (by norm_num)
        _ = 8 / 3 * K1 * L.length := by ring
    calc ‖c‖ * (1 / (piSite D s L.length pos * pTerm D j u * ↑(L.toFinset ∩ pairSupport b.1).card)) * ‖x b‖ *
          ‖adjTermCoeff b.1 Q‖ = ‖c‖ * (1 / (piSite D s L.length pos * pTerm D j u *
            ↑(L.toFinset ∩ pairSupport b.1).card) * ‖x b‖ * ‖adjTermCoeff b.1 Q‖) := by ring
      _ ≤ ‖c‖ * (8 / 3 * K1 * L.length) := mul_le_mul_of_nonneg_left key (norm_nonneg _)
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt newSites_nodup newSites_length c0 Q0 sitesL)
variable {n k : ℕ}
lemma path_norm (x : Idx n k → ℂ) (D : Tables n k) (hT : TabOK D)
    (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) (K1 : ℝ) (hK : 0 ≤ K1)
    (hq : ∀ j u, u < D.N j → ‖x (D.e j u)‖ ≤ K1 * pTerm D j u) :
    ∀ (ℓ s : ℕ) (ω : Fin ℓ → ℕ × ℕ × ℕ × ℕ) (σ : ℂ × Pauli n × List (Fin n)), GoodSt σ →
      σ.2.2.length ≤ k + k * s →
      ‖(pathC x D s ℓ ω σ).1‖ ≤ ‖σ.1‖ * ∏ i ∈ Finset.range ℓ, (8 / 3 * K1 * (σ.2.2.length + k * i)) := by
  intro ℓ
  induction ℓ with
  | zero => intro s ω σ _ _; simp [pathC]
  | succ ℓ ih =>
    intro s ω σ hg hlen
    simp only [pathC]
    obtain ⟨g1, g2⟩ := stepR_good x D s σ (ω 0) hg hk
    have hlp : 0 < σ.2.2.length := List.length_pos_of_ne_nil hg.1
    have hs := step_norm x D s K1 hK hq hT.cell_lt hT.mem σ (ω 0) hg.1 (hT.len_le s _ hlp hlen)
    have hlen' : (stepR x D s σ (ω 0)).2.2.length ≤ k + k * (s + 1) := by nlinarith
    have := ih (s + 1) (Fin.tail ω) (stepR x D s σ (ω 0)) g1 hlen'
    refine this.trans ?_
    rw [Finset.prod_range_succ']
    have hprod : ∏ i ∈ Finset.range ℓ, (8 / 3 * K1 * ((stepR x D s σ (ω 0)).2.2.length + k * i : ℝ)) ≤
        ∏ i ∈ Finset.range ℓ, (8 / 3 * K1 * (σ.2.2.length + k * (i + 1) : ℝ)) := by
      apply Finset.prod_le_prod (fun i _ => by positivity)
      intro i _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : ((stepR x D s σ (ω 0)).2.2.length : ℝ) ≤ σ.2.2.length + k := by exact_mod_cast g2
      nlinarith
    calc ‖(stepR x D s σ (ω 0)).1‖ * ∏ i ∈ Finset.range ℓ,
          (8 / 3 * K1 * ((stepR x D s σ (ω 0)).2.2.length + k * i : ℝ))
        ≤ (‖σ.1‖ * (8 / 3 * K1 * σ.2.2.length)) *
            ∏ i ∈ Finset.range ℓ, (8 / 3 * K1 * (σ.2.2.length + k * (i + 1) : ℝ)) :=
          mul_le_mul hs hprod (Finset.prod_nonneg fun i _ => by positivity) (by positivity)
      _ = _ := by push_cast; ring
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
variable {n k : ℕ}
lemma st0_good (P : Pauli n × Pauli n) (hP0 : P.1 ≠ 0) (ρ : Pauli n) : GoodSt (st0 P ρ) := by
  have hS : (sitesL P).toFinset = pairSupport P := by simp [sitesL]
  have hR : restrict (pairSupport P) ρ ∈ paulisOn (pairSupport P) := mem_paulisOn_restrict _ _
  show sitesL P ≠ [] ∧ (sitesL P).Nodup ∧ support (Q0 P (restrict (pairSupport P) ρ)) ⊆ (sitesL P).toFinset
  refine ⟨?_, Finset.sort_nodup _ _, ?_⟩
  · intro h
    have : pairSupport P = ∅ := by rw [← hS, h]; rfl
    apply hP0
    funext i; by_contra hi
    have : i ∈ pairSupport P := Finset.mem_union_left _ (by simpa [support] using hi)
    simp_all
  · rw [hS]
    simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    exact pauliProd_mem _ _ _ (pauliProd_mem _ _ _ Finset.subset_union_right hR) Finset.subset_union_left
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
variable {n k : ℕ}
lemma st0_len (P : Pauli n × Pauli n) (ρ : Pauli n) : (st0 P ρ).2.2.length = (pairSupport P).card := by
  simp [st0, sitesL]
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
variable {n k : ℕ}
theorem level_norm (x : Idx n k → ℂ) (D : Tables n k) (hT : TabOK D)
    (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) (K1 : ℝ) (hK : 0 ≤ K1)
    (hq : ∀ j u, u < D.N j → ‖x (D.e j u)‖ ≤ K1 * pTerm D j u) (t : ℝ) (ht : 0 ≤ t)
    (P : Pauli n × Pauli n) (hP0 : P.1 ≠ 0) (hP : (pairSupport P).card ≤ k) (ℓ : ℕ)
    (ρ : Pauli n) (ω : Fin ℓ → ℕ × ℕ × ℕ × ℕ) :
    ‖lval x D t P ℓ ρ ω‖ ≤ (8 / 3 * K1 * k * t) ^ ℓ := by
  classical
  have hpn := path_norm x D hT hk K1 hK hq ℓ 0 ω (st0 P ρ) (st0_good P hP0 ρ) (by rw [st0_len]; omega)
  have hc0 : ‖(st0 P ρ).1‖ = 1 := by
    simp only [st0, c0]; rw [norm_mul, norm_pauliPhase, norm_pauliPhase]; norm_num
  rw [hc0, one_mul, st0_len] at hpn
  have hprod : ∏ s ∈ Finset.range ℓ, (8 / 3 * K1 * ((pairSupport P).card + k * s : ℝ)) ≤
      (8 / 3 * K1 * k) ^ ℓ * ℓ.factorial := by
    calc ∏ s ∈ Finset.range ℓ, (8 / 3 * K1 * ((pairSupport P).card + k * s : ℝ))
        ≤ ∏ s ∈ Finset.range ℓ, (8 / 3 * K1 * k * (s + 1 : ℝ)) := by
          apply Finset.prod_le_prod (fun s _ => by positivity)
          intro s _
          have : ((pairSupport P).card : ℝ) ≤ k := by exact_mod_cast hP
          nlinarith
      _ = (8 / 3 * K1 * k) ^ ℓ * ℓ.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          congr 1
          rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  unfold lval
  rw [norm_mul, norm_mul]
  have hntr := norm_ntr_pauli (pathC x D 0 ℓ ω (st0 P ρ)).2.1 (restrict (pairSupport P) ρ)
  have hw : ‖(t : ℂ) ^ ℓ / (ℓ.factorial : ℂ)‖ = t ^ ℓ / ℓ.factorial := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_natCast]
  rw [hw]
  have hf : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos ℓ
  calc t ^ ℓ / ℓ.factorial * (‖(pathC x D 0 ℓ ω (st0 P ρ)).1‖ *
        ‖ntr (pauliMatrix (pathC x D 0 ℓ ω (st0 P ρ)).2.1 * pauliMatrix (restrict (pairSupport P) ρ))‖)
      ≤ t ^ ℓ / ℓ.factorial * ((8 / 3 * K1 * k) ^ ℓ * ℓ.factorial * 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (hpn.trans hprod) hntr (norm_nonneg _) (by positivity)
    _ = (8 / 3 * K1 * k * t) ^ ℓ := by
        field_simp
        rw [← mul_pow]; congr 1; ring
end LindbladStructLearn.Mach.U
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma PreOut.tick {k n M T : ℕ} {t : ℝ} {x u : MState} (h : PreOut k n M T t x u) : PreOut k n M T t x (tick u) :=
  { out := h.out, dur := h.dur, mem := h.mem, p0 := h.p0, p1 := h.p1, p2 := h.p2, p3 := h.p3, p4 := h.p4,
    p10 := h.p10, p11 := h.p11, p18 := h.p18, p43 := h.p43, p45 := h.p45, p46 := h.p46, p47 := h.p47,
    p250 := h.p250, r0 := h.r0, r4 := h.r4, r5 := h.r5, r6 := h.r6, int := h.int }
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.U
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (x : Idx n k → ℂ) (D : Tables n k) (hT : TabOK D)
    (hk : ∀ b : Idx n k, (pairSupport b.1).card ≤ k) (K1 : ℝ) (hK : 0 ≤ K1)
    (hq : ∀ j u, u < D.N j → ‖x (D.e j u)‖ ≤ K1 * pTerm D j u) (t : ℝ) (ht : 0 ≤ t)
    (P : Pauli n × Pauli n) (hP0 : P.1 ≠ 0) (hP : (pairSupport P).card ≤ k) (ℓ : ℕ)
    (ρ : Pauli n) (ω : Fin ℓ → ℕ × ℕ × ℕ × ℕ),
    ‖lval x D t P ℓ ρ ω‖ ≤ (8 / 3 * K1 * k * t) ^ ℓ :=
  @LindbladStructLearn.Mach.U.level_norm
end LindbladStructLearn.Mach.U
