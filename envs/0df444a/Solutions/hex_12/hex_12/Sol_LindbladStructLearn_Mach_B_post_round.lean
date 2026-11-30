-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.post_round
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:51:40.834791+00:00
-- url     : https://prove2.me/submissions/31701b83-3fbc-4af1-9a67-8da9f6a4efe8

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
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Theorems.hex_8e.hex_ec.Thm_LindbladStructLearn_Mach_B_UPD13_run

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
variable {P : Program}
lemma core_fetch {s : MState} {ins : RAMInstr} (h : P[s.core.pc]? = some (.core ins)) :
    (coreProgram P)[s.core.pc]? = some ins := by
  unfold coreProgram; rw [List.getElem?_map, h]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma dstep_core {s : MState} {ins : RAMInstr} (h : P[s.core.pc]? = some (.core ins)) :
    dstep P s = ⟨RAMStep (coreProgram P) s.core, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  unfold dstep; rw [h]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma ds_pjle_t {s : MState} {q q' t : ℕ} (h : P[s.core.pc]? = some (.core (.pjle q q' t)))
    (hc : s.core.ptrs q ≤ s.core.ptrs q') :
    dstep P s = ⟨⟨t, s.core.regs, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  rw [dstep_core h]; unfold RAMStep; simp [core_fetch h, hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma ds_pjle_f {s : MState} {q q' t : ℕ} (h : P[s.core.pc]? = some (.core (.pjle q q' t)))
    (hc : ¬ s.core.ptrs q ≤ s.core.ptrs q') :
    dstep P s = ⟨⟨s.core.pc + 1, s.core.regs, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  rw [dstep_core h]; unfold RAMStep; simp [core_fetch h, hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Plain.isDet {i : Instr} (h : Plain i) : IsDet i := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [Plain, IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma dstep_plain {P : Program} {s : MState} {i : Instr} (hf : P[s.core.pc]? = some i)
    (hp : Plain i) : dstep P s = setpc (ains i s) (s.core.pc + 1) := by
  unfold dstep; rw [hf]
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> simp_all [Plain, ains, setpc, RAMStep, core_fetch hf]
  all_goals simp_all [Plain, ains, setpc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma ains_setpc (i : Instr) (s : MState) (a : ℕ) : ains i (setpc s a) = setpc (ains i s) a := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> rfl
  all_goals rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma setpc_setpc (s : MState) (a b : ℕ) : setpc (setpc s a) b = setpc s b := rfl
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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.head {base : ℕ} {i : Instr} {l : List Instr} (h : Placed P base (i :: l)) :
    P[base]? = some i := by
  have := h 0 (by simp); simpa using this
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
variable {P : Program}
lemma getElem?_cons_append_last {α : Type*} (a j : α) (l : List α) :
    (a :: (l ++ [j]))[1 + l.length]? = some j := by
  rw [add_comm, List.getElem?_cons_succ, List.getElem?_append_right le_rfl]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma getElem?_cons_append_mid {α : Type*} (a j : α) (l r : List α) :
    (a :: (l ++ j :: r))[1 + l.length]? = some j := by
  rw [add_comm, List.getElem?_cons_succ, List.getElem?_append_right le_rfl]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma pjle_t' {s : MState} {a x y t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.pjle x y t)))
    (hc : s.core.ptrs x ≤ s.core.ptrs y) : dstep P (setpc s a) = setpc (tick s) t := by
  rw [ds_pjle_t hf hc]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma pjle_f' {s : MState} {a x y t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.pjle x y t)))
    (hc : ¬ s.core.ptrs x ≤ s.core.ptrs y) : dstep P (setpc s a) = setpc (tick s) (a + 1) := by
  rw [ds_pjle_f hf hc]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
theorem Exec.detRun {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) :
    ∀ base, Placed P base (st.comp base) → st.WF → s.output = none →
      DetRun P m (setpc s base) (setpc s' (base + st.len)) := by
  induction h with
  | ins i s hp =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some i := hP.head
    have := DetRun.single hf (Plain.isDet hwf) hout
    rw [dstep_plain hf hwf, ains_setpc, setpc_setpc] at this
    simpa [Stmt.len] using this
  | @seq a b s s1 s2 m1 m2 h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hP1 := hP.left
    have hP2 := hP.right
    rw [Stmt.comp_length] at hP2
    have r1 := ih1 base hP1 hwf.1 hout
    have r2 := ih2 (base + a.len) hP2 hwf.2 (by rw [h1.output]; exact hout)
    have := r1.trans r2
    simpa [Stmt.len, add_assoc] using this
  | @loopDone x y b s hc =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at this
    simpa [Stmt.len, add_assoc] using this
  | @loopStep x y b s s1 s2 m1 m2 hc h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := (hP.left (l2 := [.core (.pjle 0 0 base)])).right (l1 := [_])
      simpa using this
    have r1 := ih1 (base + 1) hPb hwf (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? = some (.core (.pjle 0 0 base)) := by
      have := hP (1 + b.len) (by rw [Stmt.comp_length]; simp [Stmt.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt.comp, List.singleton_append, List.cons_append]
      rw [← Stmt.comp_length b (base + 1)]
      exact getElem?_cons_append_last _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have r3 := ih2 base hP hwf (by simpa [tick] using hout1)
    have := ((r0.trans r1).trans (by simpa [setpc, tick] using r2)).trans r3
    simpa [add_comm, add_assoc, add_left_comm] using this
  | @iteT x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt.len, add_comm, add_assoc, add_left_comm] using this
  | @iteF x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt.comp_length]; simp [Stmt.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this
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
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma oW_succ (k n q : ℕ) : oW k n (q + 1) = oW k n q * rad k n (q + 1) := by
  unfold oW; rw [Finset.prod_range_succ]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma rad_pos (k n : ℕ) (hn : 1 ≤ n) (i : ℕ) : 0 < rad k n i := by
  unfold rad; split_ifs <;> omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma oval_congr (k n : ℕ) : ∀ (q : ℕ) (D E : ℕ → ℕ), (∀ i ≤ q, D i = E i) →
    oval k n q D = oval k n q E
  | 0, D, E, h => by simp [oval, h 0 le_rfl]
  | q + 1, D, E, h => by
      simp only [oval]
      rw [oval_congr k n q D E (fun i hi => h i (by omega)), h (q + 1) le_rfl]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma oval_zero (k n : ℕ) : ∀ q : ℕ, oval k n q (fun _ => 0) = 0
  | 0 => rfl
  | q + 1 => by simp [oval, oval_zero k n q]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma oval_lt (k n : ℕ) : ∀ (q : ℕ) (D : ℕ → ℕ), (∀ i ≤ q, D i < rad k n i) →
    oval k n q D < oW k n q
  | 0, D, h => by simpa [oval, oW] using h 0 le_rfl
  | q + 1, D, h => by
      have ih := oval_lt k n q D (fun i hi => h i (by omega))
      have hd := h (q + 1) le_rfl
      rw [oW_succ]; simp only [oval]
      calc oval k n q D * rad k n (q + 1) + D (q + 1)
          < oval k n q D * rad k n (q + 1) + rad k n (q + 1) := by omega
        _ = (oval k n q D + 1) * rad k n (q + 1) := by ring
        _ ≤ oW k n q * rad k n (q + 1) := Nat.mul_le_mul_right _ ih
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma oval_inj (k n : ℕ) : ∀ (q : ℕ) (D E : ℕ → ℕ), (∀ i ≤ q, D i < rad k n i) →
    (∀ i ≤ q, E i < rad k n i) → oval k n q D = oval k n q E → ∀ i ≤ q, D i = E i
  | 0, D, E, _, _, h, i, hi => by
      obtain rfl : i = 0 := by omega
      simpa [oval] using h
  | q + 1, D, E, hD, hE, h, i, hi => by
      simp only [oval] at h
      have hd := hD (q + 1) le_rfl
      have he := hE (q + 1) le_rfl
      set r := rad k n (q + 1)
      have heq : oval k n q D = oval k n q E := by
        rcases lt_trichotomy (oval k n q D) (oval k n q E) with hlt | heq | hgt
        · have : (oval k n q D + 1) * r ≤ oval k n q E * r := Nat.mul_le_mul_right _ hlt
          nlinarith
        · exact heq
        · have : (oval k n q E + 1) * r ≤ oval k n q D * r := Nat.mul_le_mul_right _ hgt
          nlinarith
      rw [heq] at h
      rcases Nat.lt_or_ge i (q + 1) with hi' | hi'
      · exact oval_inj k n q D E (fun j hj => hD j (by omega)) (fun j hj => hE j (by omega))
          heq i (by omega)
      · obtain rfl : i = q + 1 := by omega
        omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma incAt_high (k n : ℕ) : ∀ (q : ℕ) (D : ℕ → ℕ) (i : ℕ), q < i → (incAt k n q D).1 i = D i
  | 0, D, i, hi => by
      simp only [incAt]
      split_ifs <;> simp [Function.update_of_ne (show i ≠ 0 by omega)]
  | q + 1, D, i, hi => by
      simp only [incAt]
      split_ifs
      · simp [Function.update_of_ne (show i ≠ q + 1 by omega)]
      · rw [incAt_high k n q _ i (by omega)]
        simp [Function.update_of_ne (show i ≠ q + 1 by omega)]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma incAt_inRange (k n : ℕ) (hn : 1 ≤ n) : ∀ (q : ℕ) (D : ℕ → ℕ),
    (∀ i ≤ q, D i < rad k n i) → ∀ i ≤ q, (incAt k n q D).1 i < rad k n i
  | 0, D, hD, i, hi => by
      obtain rfl : i = 0 := by omega
      simp only [incAt]
      split_ifs with h1
      · simpa using h1
      · simpa using rad_pos k n hn 0
  | q + 1, D, hD, i, hi => by
      simp only [incAt]
      split_ifs with h1
      · by_cases hiq : i = q + 1
        · subst hiq; simpa using h1
        · show Function.update D (q + 1) (D (q + 1) + 1) i < rad k n i
          rw [Function.update_of_ne hiq]; exact hD i hi
      · have hD' : ∀ j ≤ q, Function.update D (q + 1) 0 j < rad k n j := by
          intro j hj
          rw [Function.update_of_ne (show j ≠ q + 1 by omega)]; exact hD j (by omega)
        rcases Nat.lt_or_ge i (q + 1) with hi' | hi'
        · exact incAt_inRange k n hn q _ hD' i (by omega)
        · obtain rfl : i = q + 1 := by omega
          rw [incAt_high k n q _ (q + 1) (by omega)]
          simpa using rad_pos k n hn (q + 1)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma incAt_spec (k n : ℕ) : ∀ (q : ℕ) (D : ℕ → ℕ), (∀ i ≤ q, D i < rad k n i) →
    ((incAt k n q D).2 = false → oval k n q (incAt k n q D).1 = oval k n q D + 1) ∧
    ((incAt k n q D).2 = true → oval k n q D + 1 = oW k n q)
  | 0, D, hD => by
      have hd := hD 0 le_rfl
      simp only [incAt]
      split_ifs with h1
      · refine ⟨fun _ => ?_, fun h => by simp at h⟩
        simp [oval]
      · refine ⟨fun h => by simp at h, fun _ => ?_⟩
        simp only [oval, oW, zero_add, Finset.prod_range_one]
        omega
  | q + 1, D, hD => by
      have hd := hD (q + 1) le_rfl
      simp only [incAt]
      split_ifs with h1
      · refine ⟨fun _ => ?_, fun h => by simp at h⟩
        simp only [oval]
        rw [oval_congr k n q (Function.update D (q + 1) (D (q + 1) + 1)) D
          (fun i hi => Function.update_of_ne (show i ≠ q + 1 by omega) _ _)]
        simp; ring
      · have hD' : ∀ j ≤ q, Function.update D (q + 1) 0 j < rad k n j := by
          intro j hj
          rw [Function.update_of_ne (show j ≠ q + 1 by omega)]; exact hD j (by omega)
        have hc : oval k n q (Function.update D (q + 1) 0) = oval k n q D :=
          oval_congr k n q _ D (fun i hi => Function.update_of_ne (show i ≠ q + 1 by omega) _ _)
        obtain ⟨ih1, ih2⟩ := incAt_spec k n q _ hD'
        have hr : rad k n (q + 1) = D (q + 1) + 1 := by omega
        refine ⟨fun hf => ?_, fun ht => ?_⟩
        · simp only [oval]
          rw [ih1 hf, hc, incAt_high k n q _ (q + 1) (by omega), hr]
          simp; ring
        · have := ih2 ht
          rw [hc] at this
          simp only [oval]
          rw [oW_succ, ← this, hr]; ring
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma incAt_flag_iff (k n : ℕ) (hn : 1 ≤ n) (q : ℕ) (D : ℕ → ℕ)
    (hD : ∀ i ≤ q, D i < rad k n i) :
    (incAt k n q D).2 = true ↔ oval k n q D + 1 = oW k n q := by
  obtain ⟨h1, h2⟩ := incAt_spec k n q D hD
  refine ⟨h2, fun h => ?_⟩
  by_contra hf
  have hf' : (incAt k n q D).2 = false := by simpa using hf
  have := oval_lt k n q _ (incAt_inRange k n hn q D hD)
  rw [h1 hf'] at this
  omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma Dseq_succ (k n j : ℕ) : Dseq k n (j + 1) = succD k n (Dseq k n j) :=
  Function.iterate_succ_apply' _ _ _
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma Kc_eq_oW (k n : ℕ) : Kc k n = oW k n (3 * k) := rfl
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Dseq_inRange (k n : ℕ) (hn : 1 ≤ n) (j : ℕ) : InRange k n (Dseq k n j) := by
  unfold InRange
  induction j with
  | zero => intro i _; simpa [Dseq] using rad_pos k n hn i
  | succ j ih =>
      rw [Dseq_succ, succD]
      exact incAt_inRange k n hn _ _ ih
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
lemma Dseq_val (k n : ℕ) (hn : 1 ≤ n) : ∀ j < Kc k n, oval k n (3 * k) (Dseq k n j) = j := by
  intro j
  induction j with
  | zero => intro _; exact oval_zero k n _
  | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hR := Dseq_inRange k n hn j
      have hf : (incAt k n (3 * k) (Dseq k n j)).2 = false := by
        by_contra hf
        have ht : (incAt k n (3 * k) (Dseq k n j)).2 = true := by simpa using hf
        rw [incAt_flag_iff k n hn _ _ hR, ih', ← Kc_eq_oW] at ht
        omega
      rw [Dseq_succ, succD, (incAt_spec k n _ _ hR).1 hf, ih']
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Dseq_inj (k n : ℕ) (hn : 1 ≤ n) (j j' : ℕ) (hj : j < Kc k n) (hj' : j' < Kc k n)
    (h : ∀ i ≤ 3 * k, Dseq k n j i = Dseq k n j' i) : j = j' := by
  rw [← Dseq_val k n hn j hj, ← Dseq_val k n hn j' hj']
  exact oval_congr k n _ _ _ h
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Dseq_surj (k n : ℕ) (hn : 1 ≤ n) (D : ℕ → ℕ) (hD : InRange k n D) :
    ∃ j < Kc k n, ∀ i ≤ 3 * k, Dseq k n j i = D i := by
  have hlt : oval k n (3 * k) D < Kc k n := oval_lt k n _ D hD
  refine ⟨oval k n (3 * k) D, hlt, ?_⟩
  exact oval_inj k n _ _ _ (Dseq_inRange k n hn _) hD (Dseq_val k n hn _ hlt)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma s_le (hD : InRange k n D) : D 0 ≤ k := by
  have := hD 0 (by omega); simp [rad] at this; omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + r) < n := by
  have := hD (1 + r) (by omega)
  rwa [rad, if_neg (by omega), if_pos (by omega)] at this
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma l1_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + k + r) < 4 := by
  have := hD (1 + k + r) (by omega)
  rwa [rad, if_neg (by omega), if_neg (by omega)] at this
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma l2_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + 2 * k + r) < 4 := by
  have := hD (1 + 2 * k + r) (by omega)
  rwa [rad, if_neg (by omega), if_neg (by omega)] at this
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma L1_val (hD : InRange k n D) (r : ℕ) (hr : r < k) : ((L1 k D r : Fin 4) : ℕ) = D (1 + k + r) :=
  Nat.mod_eq_of_lt (l1_lt hD r hr)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma L2_val (hD : InRange k n D) (r : ℕ) (hr : r < k) : ((L2 k D r : Fin 4) : ℕ) = D (1 + 2 * k + r) :=
  Nat.mod_eq_of_lt (l2_lt hD r hr)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_strict (hv : validD k D) (hs : D 0 ≤ k) {r r' : ℕ} (h : r < r') (h' : r' < D 0) :
    D (1 + r) < D (1 + r') := by
  induction r' with
  | zero => omega
  | succ m ih =>
    have step : D (1 + m) < D (1 + (m + 1)) := ((hv m (by omega)).2 (by omega)).2 (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h1
    · exact lt_trans (ih h1 (by omega)) step
    · subst h1; exact step
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_inj (hv : validD k D) (hs : D 0 ≤ k) {r r' : ℕ} (h : r < D 0) (h' : r' < D 0)
    (he : D (1 + r) = D (1 + r')) : r = r' := by
  rcases lt_trichotomy r r' with h1 | h1 | h1
  · have := site_strict hv hs h1 h'; omega
  · exact h1
  · have := site_strict hv hs h1 h; omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma pairOf_site (hD : InRange k n D) (hv : validD k D) (r : ℕ) (hr : r < D 0) (i : Fin n)
    (hi : (i : ℕ) = D (1 + r)) :
    (pairOf n k D).1 i = L1 k D r ∧ (pairOf n k D).2 i = L2 k D r := by
  have hs := s_le hD
  have key : ∀ h : ∃ r', r' < D 0 ∧ D (1 + r') = (i : ℕ), Nat.find h = r := fun h =>
    site_inj hv hs (Nat.find_spec h).1 hr ((Nat.find_spec h).2.trans hi)
  unfold pairOf
  dsimp only
  constructor
  · split_ifs with h
    · apply Fin.ext; simp only [L1]; rw [key h]
    · exact absurd ⟨r, hr, hi.symm⟩ h
  · split_ifs with h
    · apply Fin.ext; simp only [L2]; rw [key h]
    · exact absurd ⟨r, hr, hi.symm⟩ h
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma pairOf_off (i : Fin n) (hi : ∀ r < D 0, D (1 + r) ≠ i) :
    (pairOf n k D).1 i = 0 ∧ (pairOf n k D).2 i = 0 := by
  unfold pairOf
  dsimp only
  have : ¬ ∃ r, r < D 0 ∧ D (1 + r) = (i : ℕ) := fun ⟨r, hr, he⟩ => hi r hr he
  simp only [dif_neg this, and_self]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
/-- the sites of a record -/
def sig (hD : InRange k n D) (r : Fin (D 0)) : Fin n :=
  ⟨D (1 + r), site_lt hD r (lt_of_lt_of_le r.2 (s_le hD))⟩
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma sig_inj (hD : InRange k n D) (hv : validD k D) : Function.Injective (sig hD) := by
  intro r r' h
  have := congrArg Fin.val h
  exact Fin.ext (site_inj hv (s_le hD) r.2 r'.2 this)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma sig_strictMono (hD : InRange k n D) (hv : validD k D) : StrictMono (sig hD) := by
  intro r r' h
  exact site_strict hv (s_le hD) h r'.2
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
def sigE (hD : InRange k n D) (hv : validD k D) : Fin (D 0) ↪ Fin n := ⟨sig hD, sig_inj hD hv⟩
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma mem_pairSupport {P : Pauli n × Pauli n} (i : Fin n) :
    i ∈ pairSupport P ↔ P.1 i ≠ 0 ∨ P.2 i ≠ 0 := by
  simp [pairSupport, support]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma supp_eq (hD : InRange k n D) (hv : validD k D) :
    pairSupport (pairOf n k D) = Finset.univ.map (sigE hD hv) := by
  have hs := s_le hD
  ext i
  rw [mem_pairSupport]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  by_cases hex : ∃ r < D 0, D (1 + r) = i
  · obtain ⟨r, hr, he⟩ := hex
    have h := pairOf_site hD hv r hr i he.symm
    rw [h.1, h.2]
    refine ⟨fun _ => ⟨⟨r, hr⟩, Fin.ext he⟩, fun _ => ?_⟩
    have hnz := ((hv r (by omega)).2 hr).1
    by_contra hc
    push Not at hc
    apply hnz
    have a := congrArg Fin.val hc.1
    have b := congrArg Fin.val hc.2
    rw [L1_val hD r (by omega)] at a
    rw [L2_val hD r (by omega)] at b
    exact ⟨a, b⟩
  · push Not at hex
    have h := pairOf_off (k := k) i hex
    rw [h.1, h.2]
    simp only [ne_eq, not_true_eq_false, or_self, false_iff, not_exists]
    intro r hr
    exact hex r r.2 (congrArg Fin.val hr)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem card_pairOf (hD : InRange k n D) (hv : validD k D) :
    (pairSupport (pairOf n k D)).card = D 0 := by
  rw [supp_eq hD hv, Finset.card_map, Finset.card_univ, Fintype.card_fin]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem recordPair_invalid (im : ℤ → ℤ) (b : ℤ) (h : im b = k + 1) : recordPair n k im b = none := by
  unfold recordPair
  dsimp only
  rw [if_neg]
  rw [h]; omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem recordPair_valid (hD : InRange k n D) (hv : validD k D) (im : ℤ → ℤ) (b : ℤ)
    (him : ∀ i ≤ 3 * k, im (b + i) = D i) :
    recordPair n k im b = some (pairOf n k D) := by
  have hs := s_le hD
  have h0 : im b = D 0 := by simpa using him 0 (by omega)
  have hsN : (im b).toNat = D 0 := by rw [h0]; simp
  have hsite : ∀ r : ℕ, r < D 0 → im (b + 1 + r) = D (1 + r) := fun r hr => by
    have := him (1 + r) (by omega); push_cast at this; rw [← this]; ring_nf
  have hl1 : ∀ r : ℕ, r < D 0 → im (b + 1 + k + r) = D (1 + k + r) := fun r hr => by
    have := him (1 + k + r) (by omega); push_cast at this; rw [← this]; ring_nf
  have hl2 : ∀ r : ℕ, r < D 0 → im (b + 1 + 2 * k + r) = D (1 + 2 * k + r) := fun r hr => by
    have := him (1 + 2 * k + r) (by omega); push_cast at this; rw [← this]; ring_nf
  unfold recordPair
  dsimp only
  rw [if_pos]
  swap
  · refine ⟨by rw [h0]; omega, by rw [h0]; omega, ?_, ?_⟩
    · intro r hr
      rw [hsN] at hr
      rw [hsite r hr, hl1 r hr, hl2 r hr]
      have := site_lt hD r (by omega)
      have := l1_lt hD r (by omega)
      have := l2_lt hD r (by omega)
      omega
    · intro r hr
      rw [hsN] at hr
      have e1 := hsite r (by omega)
      have e2 := hsite (r + 1) hr
      have := site_strict hv hs (by omega : r < r + 1) hr
      push_cast at e2 ⊢
      rw [e1, e2]; exact_mod_cast this
  congr 1
  have equiv : ∀ (i : Fin n) (r : ℕ), (r < (im b).toNat ∧ im (b + 1 + r) = ((i : ℕ) : ℤ)) ↔
      (r < D 0 ∧ D (1 + r) = (i : ℕ)) := by
    intro i r
    rw [hsN]
    constructor
    · rintro ⟨hr, he⟩; rw [hsite r hr] at he; exact ⟨hr, by exact_mod_cast he⟩
    · rintro ⟨hr, he⟩; rw [hsite r hr]; exact ⟨hr, by exact_mod_cast he⟩
  refine Prod.ext ?_ ?_ <;> funext i <;> dsimp only
  · by_cases hex : ∃ r < D 0, D (1 + r) = i
    · obtain ⟨r, hr, he⟩ := hex
      rw [(pairOf_site hD hv r hr i he.symm).1]
      split_ifs with h
      · have hf := (equiv i _).1 (Nat.find_spec h)
        have : Nat.find h = r := site_inj hv hs hf.1 hr (hf.2.trans he.symm)
        apply Fin.ext; simp only [L1]; rw [this, hl1 r hr]; simp
      · exact absurd ⟨r, (equiv i r).2 ⟨hr, he⟩⟩ h
    · push Not at hex
      rw [(pairOf_off (k := k) i hex).1]
      split_ifs with h
      · obtain ⟨r, hr⟩ := h
        exact absurd ((equiv i r).1 hr).2 (hex r ((equiv i r).1 hr).1)
      · rfl
  · by_cases hex : ∃ r < D 0, D (1 + r) = i
    · obtain ⟨r, hr, he⟩ := hex
      rw [(pairOf_site hD hv r hr i he.symm).2]
      split_ifs with h
      · have hf := (equiv i _).1 (Nat.find_spec h)
        have : Nat.find h = r := site_inj hv hs hf.1 hr (hf.2.trans he.symm)
        apply Fin.ext; simp only [L2]; rw [this, hl2 r hr]; simp
      · exact absurd ⟨r, (equiv i r).2 ⟨hr, he⟩⟩ h
    · push Not at hex
      rw [(pairOf_off (k := k) i hex).2]
      split_ifs with h
      · obtain ⟨r, hr⟩ := h
        exact absurd ((equiv i r).1 hr).2 (hex r ((equiv i r).1 hr).1)
      · rfl
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma pos_cases (i : ℕ) (hi : i ≤ 3 * k) : i = 0 ∨ (∃ r < k, i = 1 + r) ∨
    (∃ r < k, i = 1 + k + r) ∨ (∃ r < k, i = 1 + 2 * k + r) := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  by_cases h1 : i ≤ k
  · exact Or.inr (Or.inl ⟨i - 1, by omega, by omega⟩)
  by_cases h2 : i ≤ 2 * k
  · exact Or.inr (Or.inr (Or.inl ⟨i - 1 - k, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i - 1 - 2 * k, by omega, by omega⟩))
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem exists_code (hn : 0 < n) (Q : Pauli n × Pauli n) (hQ : (pairSupport Q).card ≤ k) :
    ∃ D, InRange k n D ∧ validD k D ∧ pairOf n k D = Q := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = pairSupport Q := ⟨_, rfl⟩
  rw [← hS] at hQ
  have hmemS : ∀ i, i ∈ S ↔ Q.1 i ≠ 0 ∨ Q.2 i ≠ 0 := fun i => hS ▸ mem_pairSupport i
  let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  let f : ℕ → ℕ := fun r => if h : r < S.card then (e ⟨r, h⟩ : ℕ) else 0
  let g1 : ℕ → ℕ := fun r => if h : r < S.card then (Q.1 (e ⟨r, h⟩) : ℕ) else 0
  let g2 : ℕ → ℕ := fun r => if h : r < S.card then (Q.2 (e ⟨r, h⟩) : ℕ) else 0
  let D : ℕ → ℕ := fun i => if i = 0 then S.card else if i ≤ k then f (i - 1) else
    if i ≤ 2 * k then g1 (i - 1 - k) else g2 (i - 1 - 2 * k)
  have hD0 : D 0 = S.card := by simp [D]
  have hD1 : ∀ r < k, D (1 + r) = f r := by
    intro r hr; simp only [D]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  have hD2 : ∀ r < k, D (1 + k + r) = g1 r := by
    intro r hr; simp only [D]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  have hD3 : ∀ r, D (1 + 2 * k + r) = g2 r := by
    intro r; simp only [D]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 1; omega
  have hemem : ∀ j, e j ∈ S := fun j => Finset.orderEmbOfFin_mem S rfl j
  have hIR : InRange k n D := by
    intro i hi
    rcases pos_cases i hi with h | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · subst h; rw [hD0]; simp [rad]; omega
    · rw [hD1 r hr, rad, if_neg (by omega), if_pos (by omega)]
      simp only [f]; split_ifs
      · exact Fin.isLt _
      · exact hn
    · rw [hD2 r hr, rad, if_neg (by omega), if_neg (by omega)]
      simp only [g1]; split_ifs
      · exact Fin.isLt _
      · norm_num
    · rw [hD3 r, rad, if_neg (by omega), if_neg (by omega)]
      simp only [g2]; split_ifs
      · exact Fin.isLt _
      · norm_num
  have hV : validD k D := by
    intro r hr
    rw [hD0, hD1 r hr, hD2 r hr, hD3 r]
    refine ⟨fun h => ?_, fun h => ⟨?_, fun h' => ?_⟩⟩
    · simp only [f, g1, g2, dif_neg (show ¬ r < S.card by omega), and_self]
    · simp only [g1, g2, dif_pos h]
      rintro ⟨h1, h2⟩
      rcases (hmemS _).1 (hemem ⟨r, h⟩) with h3 | h3
      · exact h3 (Fin.ext h1)
      · exact h3 (Fin.ext h2)
    · rw [hD1 (r + 1) (by omega)]
      simp only [f, dif_pos h, dif_pos h']
      exact e.strictMono (show (⟨r, h⟩ : Fin S.card) < ⟨r + 1, h'⟩ from Fin.mk_lt_mk.2 (by omega))
  refine ⟨D, hIR, hV, ?_⟩
  have key : ∀ i, (i ∈ S → ∃ j : Fin S.card, j.val < D 0 ∧ (i : ℕ) = D (1 + j) ∧
      (L1 k D j = Q.1 i ∧ L2 k D j = Q.2 i)) := by
    intro i hi
    have : i ∈ Set.range e := by
      simp only [e]; rw [Finset.range_orderEmbOfFin]; exact hi
    obtain ⟨j, hj⟩ := this
    have hjk : (j : ℕ) < k := lt_of_lt_of_le j.2 hQ
    refine ⟨j, by rw [hD0]; exact j.2, ?_, ?_, ?_⟩
    · rw [hD1 j hjk]; simp only [f, dif_pos j.2]; rw [← hj]
    · apply Fin.ext; rw [L1_val hIR j hjk, hD2 j hjk]; simp only [g1, dif_pos j.2]; rw [← hj]
    · apply Fin.ext; rw [L2_val hIR j hjk, hD3 j]; simp only [g2, dif_pos j.2]; rw [← hj]
  have off : ∀ i, i ∉ S → ∀ r < D 0, D (1 + r) ≠ i := by
    intro i hi r hr he
    rw [hD0] at hr
    rw [hD1 r (by omega)] at he
    simp only [f, dif_pos hr] at he
    exact hi (Fin.ext he ▸ hemem _)
  refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i ∈ S
  · obtain ⟨j, hj, hji, hl, -⟩ := key i hi
    rw [(pairOf_site hIR hV j hj i hji).1, hl]
  · rw [(pairOf_off (k := k) i (off i hi)).1]
    have := (hmemS i).not.1 hi; push Not at this; exact this.1.symm
  · obtain ⟨j, hj, hji, -, hl⟩ := key i hi
    rw [(pairOf_site hIR hV j hj i hji).2, hl]
  · rw [(pairOf_off (k := k) i (off i hi)).2]
    have := (hmemS i).not.1 hi; push Not at this; exact this.2.symm
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem code_unique (D D' : ℕ → ℕ) (hD : InRange k n D) (hv : validD k D) (hD' : InRange k n D')
    (hv' : validD k D') (h : pairOf n k D = pairOf n k D') : ∀ i ≤ 3 * k, D i = D' i := by
  have h0 : D 0 = D' 0 := by rw [← card_pairOf hD hv, ← card_pairOf hD' hv', h]
  have hs := s_le hD
  have hs' := s_le hD'
  set S := pairSupport (pairOf n k D) with hS
  have hcard : S.card = D 0 := card_pairOf hD hv
  have mem1 : ∀ r, sig hD r ∈ S := by
    intro r; rw [hS, supp_eq hD hv]; exact Finset.mem_map_of_mem _ (Finset.mem_univ r)
  have mem2 : ∀ r, sig hD' (Fin.cast h0 r) ∈ S := by
    intro r; rw [hS, h, supp_eq hD' hv']; exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have e1 := Finset.orderEmbOfFin_unique hcard mem1 (sig_strictMono hD hv)
  have e2 := Finset.orderEmbOfFin_unique hcard mem2
    ((sig_strictMono hD' hv').comp (Fin.cast_strictMono h0))
  have hsite : ∀ r (hr : r < D 0), sig hD ⟨r, hr⟩ = sig hD' ⟨r, h0 ▸ hr⟩ := by
    intro r hr
    have := congrFun (e1.trans e2.symm) ⟨r, hr⟩
    exact this
  have hsite' : ∀ r < D 0, D (1 + r) = D' (1 + r) := fun r hr => congrArg Fin.val (hsite r hr)
  have hlet : ∀ r < D 0, D (1 + k + r) = D' (1 + k + r) ∧ D (1 + 2 * k + r) = D' (1 + 2 * k + r) := by
    intro r hr
    have hr' : r < D' 0 := h0 ▸ hr
    have a := pairOf_site hD hv r hr (sig hD ⟨r, hr⟩) rfl
    have b := pairOf_site hD' hv' r hr' (sig hD ⟨r, hr⟩) (by rw [hsite r hr]; rfl)
    rw [h] at a
    rw [← L1_val hD r (by omega), ← L1_val hD' r (by omega), ← L2_val hD r (by omega),
      ← L2_val hD' r (by omega), ← a.1, ← a.2, b.1, b.2]
    exact ⟨rfl, rfl⟩
  intro i hi
  rcases pos_cases i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact h0
  · by_cases hr0 : r < D 0
    · exact hsite' r hr0
    · rw [((hv r hr).1 (by omega)).1, ((hv' r hr).1 (by omega)).1]
  · by_cases hr0 : r < D 0
    · exact (hlet r hr0).1
    · rw [((hv r hr).1 (by omega)).2.1, ((hv' r hr).1 (by omega)).2.1]
  · by_cases hr0 : r < D 0
    · exact (hlet r hr0).2
    · rw [((hv r hr).1 (by omega)).2.2, ((hv' r hr).1 (by omega)).2.2]
end LindbladStructLearn.Rec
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
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma validD_congr (k n : ℕ) (D D' : ℕ → ℕ) (hD : InRange k n D) (h : ∀ i ≤ 3 * k, D i = D' i) :
    validD k D ↔ validD k D' := by
  have hs := s_le hD
  have h0 : D 0 = D' 0 := h 0 (by omega)
  unfold validD
  constructor
  · intro hv r hr
    obtain ⟨a, b⟩ := hv r hr
    rw [← h0, ← h (1 + r) (by omega), ← h (1 + k + r) (by omega), ← h (1 + 2 * k + r) (by omega)]
    refine ⟨a, fun hr' => ⟨(b hr').1, fun hr'' => ?_⟩⟩
    rw [← h (1 + (r + 1)) (by omega)]; exact (b hr').2 hr''
  · intro hv r hr
    obtain ⟨a, b⟩ := hv r hr
    rw [← h0, ← h (1 + r) (by omega), ← h (1 + k + r) (by omega), ← h (1 + 2 * k + r) (by omega)] at a b
    refine ⟨a, fun hr' => ⟨(b hr').1, fun hr'' => ?_⟩⟩
    have := (b hr').2 hr''
    rw [← h (1 + (r + 1)) (by omega)] at this; exact this
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma pairOf_congr (k n : ℕ) (D D' : ℕ → ℕ) (hD : InRange k n D) (h : ∀ i ≤ 3 * k, D i = D' i) :
    pairOf n k D = pairOf n k D' := by
  classical
  have hs := s_le hD
  have h0 : D 0 = D' 0 := h 0 (by omega)
  have hp : ∀ (i : ℕ) (r : ℕ), (r < D 0 ∧ D (1 + r) = i) ↔ (r < D' 0 ∧ D' (1 + r) = i) := by
    intro i r
    constructor
    · rintro ⟨a, b⟩; exact ⟨h0 ▸ a, by rw [← h (1 + r) (by omega)]; exact b⟩
    · rintro ⟨a, b⟩; exact ⟨h0 ▸ a, by rw [h (1 + r) (by omega)]; exact b⟩
  have key : ∀ (i : ℕ) (hex : ∃ r, r < D 0 ∧ D (1 + r) = i) (hex' : ∃ r, r < D' 0 ∧ D' (1 + r) = i),
      Nat.find hex = Nat.find hex' := by
    intro i hex hex'
    apply le_antisymm
    · exact Nat.find_min' hex ((hp i _).mpr (Nat.find_spec hex'))
    · exact Nat.find_min' hex' ((hp i _).mp (Nat.find_spec hex))
  unfold pairOf
  ext i
  · simp only
    by_cases hex : ∃ r, r < D 0 ∧ D (1 + r) = (i : ℕ)
    · have hex' : ∃ r, r < D' 0 ∧ D' (1 + r) = (i : ℕ) := by
        obtain ⟨r, hr⟩ := hex; exact ⟨r, (hp i r).mp hr⟩
      rw [dif_pos hex, dif_pos hex']
      show D (1 + k + Nat.find hex) % 4 = D' (1 + k + Nat.find hex') % 4
      rw [← key i hex hex']
      have := (Nat.find_spec hex).1
      rw [h (1 + k + Nat.find hex) (by omega)]
    · have hex' : ¬ ∃ r, r < D' 0 ∧ D' (1 + r) = (i : ℕ) := by
        rintro ⟨r, hr⟩; exact hex ⟨r, (hp i r).mpr hr⟩
      rw [dif_neg hex, dif_neg hex']
  · simp only
    by_cases hex : ∃ r, r < D 0 ∧ D (1 + r) = (i : ℕ)
    · have hex' : ∃ r, r < D' 0 ∧ D' (1 + r) = (i : ℕ) := by
        obtain ⟨r, hr⟩ := hex; exact ⟨r, (hp i r).mp hr⟩
      rw [dif_pos hex, dif_pos hex']
      show D (1 + 2 * k + Nat.find hex) % 4 = D' (1 + 2 * k + Nat.find hex') % 4
      rw [← key i hex hex']
      have := (Nat.find_spec hex).1
      rw [h (1 + 2 * k + Nat.find hex) (by omega)]
    · have hex' : ¬ ∃ r, r < D' 0 ∧ D' (1 + r) = (i : ℕ) := by
        rintro ⟨r, hr⟩; exact hex ⟨r, (hp i r).mpr hr⟩
      rw [dif_neg hex, dif_neg hex']
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma recCell_valid (k n j : ℕ) (hv : validD k (Dseq k n j)) (i : ℕ) : recCell k n j i = Dseq k n j i := by
  unfold recCell; split_ifs with h
  · subst h; rfl
  · rfl
end LindbladStructLearn.Mach.A1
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
variable {P : Program}
lemma jle_t' {s : MState} {a r t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.jle r t)))
    (hc : s.core.regs r ≤ 0) : dstep P (setpc s a) = setpc (tick s) t := by
  have hc' := core_fetch hf
  simp only [setpc_pc] at hc'
  rw [dstep_core hf]; unfold RAMStep; simp [hc', hc, setpc, tick]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma jle_f' {s : MState} {a r t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.jle r t)))
    (hc : ¬ s.core.regs r ≤ 0) : dstep P (setpc s a) = setpc (tick s) (a + 1) := by
  have hc' := core_fetch hf
  simp only [setpc_pc] at hc'
  rw [dstep_core hf]; unfold RAMStep; simp [hc', hc, setpc, tick]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
theorem Exec2.detRun {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) :
    ∀ base, Placed P base (st.comp base) → st.WF → s.output = none →
      DetRun P m (setpc s base) (setpc s' (base + st.len)) := by
  induction h with
  | ins i s hp =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some i := hP.head
    have := DetRun.single hf (Plain.isDet hwf) hout
    rw [dstep_plain hf hwf, ains_setpc, setpc_setpc] at this
    simpa [Stmt2.len] using this
  | @seq a b s s1 s2 m1 m2 h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hP1 := hP.left
    have hP2 := hP.right
    rw [Stmt2.comp_length] at hP2
    have r1 := ih1 base hP1 hwf.1 hout
    have r2 := ih2 (base + a.len) hP2 hwf.2 (by rw [h1.output]; exact hout)
    have := r1.trans r2
    simpa [Stmt2.len, add_assoc] using this
  | @loopDone x y b s hc =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at this
    simpa [Stmt2.len, add_assoc] using this
  | @loopStep x y b s s1 s2 m1 m2 hc h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := (hP.left (l2 := [.core (.pjle 0 0 base)])).right (l1 := [_])
      simpa using this
    have r1 := ih1 (base + 1) hPb hwf (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? = some (.core (.pjle 0 0 base)) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_last _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have r3 := ih2 base hP hwf (by simpa [tick] using hout1)
    have := ((r0.trans r1).trans (by simpa [setpc, tick] using r2)).trans r3
    simpa [add_comm, add_assoc, add_left_comm] using this
  | @iteT x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt2.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt2.len, add_comm, add_assoc, add_left_comm] using this
  | @iteF x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt2.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this

  | @iteRT r a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.jle r (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [jle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.jle r (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.jle r (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt2.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt2.len, add_comm, add_assoc, add_left_comm] using this
  | @iteRF r a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.jle r (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [jle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt2.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- loop rule with an indexed invariant -/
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
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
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
/-- loop rule in `Runs` form: an indexed invariant `Inv j` for `j ≤ T` -/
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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.last {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ} (h : Q (ains i s))
    (hc : 1 ≤ c) : Runs (.ins i) s Q c := (Runs.ins hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Supplement
variable {n k : ℕ}
open Classical in
/-- decoding a halted state whose records carry values `V j` -/
lemma decode_V (hn : 1 ≤ n) (H : MState) (p : ℤ) (V : ℕ → ℂ)
    (hout : H.output = some p) (hcnt : H.intMem p = Kc k n) (hrec : RecMem n k H.intMem p)
    (Q : Pauli n × Pauli n) (hQ : (pairSupport Q).card ≤ k)
    (hval : ∀ j < Kc k n, validD k (Dseq k n j) → pairOf n k (Dseq k n j) = Q →
      H.core.mem (recA k p j + 3 * k + 1) = (V j).re ∧ H.core.mem (recA k p j + 3 * k + 2) = (V j).im) :
    ∃ j0 < Kc k n, validD k (Dseq k n j0) ∧ pairOf n k (Dseq k n j0) = Q ∧ decode n k H Q = V j0 := by
  obtain ⟨D, hD, hvD, hDQ⟩ := exists_code (by omega) Q hQ
  obtain ⟨j0, hj0, hagree⟩ := Dseq_surj k n hn D hD
  have hD0 := Dseq_inRange k n hn j0
  have hv0 : validD k (Dseq k n j0) := (A1.validD_congr k n D _ hD (fun i hi => (hagree i hi).symm)).mp hvD
  have hQ0 : pairOf n k (Dseq k n j0) = Q := by
    rw [← hDQ]; exact A1.pairOf_congr k n _ _ hD0 hagree
  refine ⟨j0, hj0, hv0, hQ0, ?_⟩
  have hb : ∀ j : ℕ, p + 1 + (j : ℤ) * (3 * k + 3) = recA k p j := fun j => rfl
  have hrp : ∀ j < Kc k n, recordPair n k H.intMem (recA k p j) =
      if validD k (Dseq k n j) then some (pairOf n k (Dseq k n j)) else none := by
    intro j hj
    split_ifs with hv
    · apply recordPair_valid (Dseq_inRange k n hn j) hv
      intro i hi; rw [hrec j hj i hi, A1.recCell_valid k n j hv]
    · apply recordPair_invalid
      have := hrec j hj 0 (by omega)
      simp only [Nat.cast_zero, add_zero] at this
      rw [this]; unfold A1.recCell; simp [hv]
  unfold decode
  rw [hout]
  simp only []
  rw [hcnt, Int.toNat_natCast]
  rw [Finset.sum_eq_single j0]
  · simp only [hb, hrp j0 hj0, if_pos hv0, hQ0]
    rw [if_pos trivial]
    obtain ⟨v1, v2⟩ := hval j0 hj0 hv0 hQ0
    rw [v1, v2]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    simp only [hb, hrp j hj]
    by_cases hv : validD k (Dseq k n j)
    · rw [if_pos hv]
      by_cases h : some (pairOf n k (Dseq k n j)) = some Q
      · exfalso; apply hne
        have hpq : pairOf n k (Dseq k n j) = pairOf n k (Dseq k n j0) := by
          rw [hQ0]; exact Option.some_injective _ h
        exact Dseq_inj k n hn j j0 hj hj0
          (code_unique _ _ (Dseq_inRange k n hn j) hv hD0 hv0 hpq)
      · rw [if_neg h]
    · rw [if_neg hv, if_neg (by simp)]
  · intro h; exact absurd (Finset.mem_range.mpr hj0) h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma recA_inj (p : ℤ) (j j' : ℕ) (c c' : ℤ) (hc : 0 ≤ c) (hc' : c ≤ 3 * k + 2) (hd : 0 ≤ c') (hd' : c' ≤ 3 * k + 2)
    (h : recA k p j + c = recA k p j' + c') : j = j' ∧ c = c' := by
  unfold recA at h
  have hjj : j = j' := by
    rcases lt_trichotomy j j' with hl | hl | hl
    · exfalso
      have : (j : ℤ) + 1 ≤ j' := by exact_mod_cast hl
      have : ((j : ℤ) + 1) * (3 * k + 3) ≤ (j' : ℤ) * (3 * k + 3) := by
        apply mul_le_mul_of_nonneg_right this; positivity
      nlinarith
    · exact hl
    · exfalso
      have : (j' : ℤ) + 1 ≤ j := by exact_mod_cast hl
      have : ((j' : ℤ) + 1) * (3 * k + 3) ≤ (j : ℤ) * (3 * k + 3) := by
        apply mul_le_mul_of_nonneg_right this; positivity
      nlinarith
  subst hjj
  exact ⟨rfl, by linarith⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma p_lt_recA (p : ℤ) (j : ℕ) : p < recA k p j := by
  unfold recA; have : (0 : ℤ) ≤ j * (3 * k + 3) := by positivity
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_mid {P : Program} (A code B : List Instr) (hP : P = A ++ code ++ B) (base : ℕ) (hb : base = A.length) :
    Placed P base code := by
  intro i hi; subst hP hb
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]
end LindbladStructLearn.Mach.B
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog13_eq (k : ℕ) : prog13 k = M13 k ++ tail13 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma M13_len (k : ℕ) : (M13 k).length = aT13 k := by simp [M13, aT13]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail13_eq (k : ℕ) : tail13 k = s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ s9 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail_placed (k : ℕ) (pre code post : List Instr) (h : tail13 k = pre ++ code ++ post) :
    Placed (prog13 k) (aT13 k + pre.length) code :=
  placed_mid (M13 k ++ pre) code post (by rw [prog13_eq, h]; simp) _ (by simp [M13_len])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail_get (k : ℕ) (pre post : List Instr) (c : Instr) (h : tail13 k = pre ++ [c] ++ post) :
    (prog13 k)[aT13 k + pre.length]? = some c := by
  have := tail_placed k pre [c] post h 0 (by simp)
  simpa using this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l3 (k : ℕ) : (s3 k).length = (PRE13b k).len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l6 (k : ℕ) : (s6 k).length = INIT13.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l8 (k : ℕ) : (s8 k).length = UPD13.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_UPD (k : ℕ) : Placed (prog13 k) (aU13 k) (UPD13.comp (aU13 k)) := by
  have := tail_placed k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7) (s8 k) (s9 k)
    (by simp only [tail13_eq, List.append_assoc])
  simp only [List.length_append, l1, l3, l6] at this
  have e : aT13 k + (PRE13a.len + (s2 k).length + (PRE13b k).len + (s4 k).length + s5.length + INIT13.len +
      s7.length) = aU13 k := by
    simp [s2, s4, s5, s7, aU13, aI13, aZ13]; omega
  rw [e] at this; exact this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_UPDj (k : ℕ) : (prog13 k)[aU13 k + UPD13.len]? = some (.core (.pjle 310 309 (aF13 k))) ∧
    (prog13 k)[aU13 k + UPD13.len + 1]? = some (.core (.pjle 0 0 aR)) ∧
    (prog13 k)[aF13 k]? = some (.halt 12) := by
  have e : ∀ L : List Instr, aT13 k + (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ L).length =
      aU13 k + UPD13.len + L.length := by
    intro L
    simp only [List.length_append, l1, l3, l6, l8]
    simp [s2, s4, s5, s7, aU13, aI13, aZ13]; omega
  refine ⟨?_, ?_, ?_⟩
  · have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ [])
      [.core (.pjle 0 0 aR), .halt 12] (.core (.pjle 310 309 (aF13 k)))
      (by simp only [tail13_eq, s9, List.append_assoc, List.append_nil]; rfl)
    rw [e] at this; simpa using this
  · have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ [.core (.pjle 310 309 (aF13 k))])
      [.halt 12] (.core (.pjle 0 0 aR))
      (by simp only [tail13_eq, s9, List.append_assoc]; rfl)
    rw [e] at this; simpa using this
  · have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++
      [.core (.pjle 310 309 (aF13 k)), .core (.pjle 0 0 aR)]) [] (.halt 12)
      (by simp only [tail13_eq, s9, List.append_assoc]; rfl)
    rw [e] at this; simpa [aF13] using this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_gt36 (k : ℕ) (p : ℤ) (hp : 36 ≤ p) (j : ℕ) : 36 < recA k p j := by
  have := p_lt_recA (k := k) p j; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma pj_det {P : Program} {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) :
    DetRun P 1 (setpc t a) (setpc (tick t) tg) := by
  have hf' : P[(setpc t a).core.pc]? = some (.core (.pjle x y tg)) := by simpa using hf
  have h := DetRun.single hf' trivial (by simpa using hout)
  rwa [pjle_t' hf' hc] at h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma stmt_det {P : Program} {st : Stmt2} {s : MState} {Q : MState → Prop} {c base : ℕ} (h : Runs st s Q c)
    (hP : Placed P base (st.comp base)) (hwf : st.WF) (hout : s.output = none) :
    ∃ u m, DetRun P m (setpc s base) (setpc u (base + st.len)) ∧ m ≤ c ∧ Q u := by
  obtain ⟨u, m, he, hm, hq⟩ := h
  exact ⟨u, m, he.detRun base hP hwf hout, hm, hq⟩
end LindbladStructLearn.Mach.B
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
lemma PB.add {X Y : Op (Qubits n)} {m : ℕ} {B B' : ℝ} (h : PB X m B) (h' : PB Y m B') :
    PB (X + Y) m (B + B') := by
  obtain ⟨c, hX, hb, hs⟩ := h
  obtain ⟨d, hY, hb', hs'⟩ := h'
  refine ⟨c + d, ?_, ?_, ?_⟩
  · rw [hX, hY, ← Finset.sum_add_distrib]; simp [add_smul]
  · calc ∑ R, ‖(c + d) R‖ ≤ ∑ R, (‖c R‖ + ‖d R‖) :=
          Finset.sum_le_sum fun R _ => norm_add_le _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ B + B' := add_le_add hb hb'
  · intro R hR
    by_cases hc : c R = 0
    · have : d R ≠ 0 := by simpa [hc] using hR
      exact hs' R this
    · exact hs R hc
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma hamVec_eq_zero_of {x : HIdx n k → ℂ} {P : Pauli n × Pauli n}
    (h : ¬ (P.2 = 0 ∧ P.1 ≠ 0 ∧ (support P.1).card ≤ k)) : hamVec x P = 0 := by
  unfold hamVec; rw [dif_neg h]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
/-- thresholding a complex number by its real and imaginary parts -/
lemma thr_eq (τ : ℝ) (hτ : 0 ≤ τ) (z : ℂ) :
    thrRe τ z.re z.im = (if ‖z‖ ≤ τ then 0 else z).re ∧ thrIm τ z.re z.im = (if ‖z‖ ≤ τ then 0 else z).im := by
  have e : (z.re * z.re + z.im * z.im - τ * τ ≤ 0) ↔ ‖z‖ ≤ τ := by
    have h1 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
    constructor
    · intro h
      have : ‖z‖ ^ 2 ≤ τ ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hτ (by norm_num)).1 this
    · intro h
      have : ‖z‖ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      nlinarith
  unfold thrRe thrIm
  by_cases h : ‖z‖ ≤ τ
  · rw [if_pos (e.2 h), if_pos (e.2 h), if_pos h]; simp
  · rw [if_neg (fun h' => h (e.1 h')), if_neg (fun h' => h (e.1 h')), if_neg h]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
open Classical in
/-- decoding a state with the records in place: the value cells of the record of a pair -/
lemma decode_rec (hn : 1 ≤ n) (H : MState) (p : ℤ) (hout : H.output = some p) (hcnt : H.intMem p = Kc k n)
    (hrec : RecMem n k H.intMem p) (jr : ℕ) (hjr : jr < Kc k n) (hv : validD k (Dseq k n jr)) :
    decode n k H (pairOf n k (Dseq k n jr)) =
      ⟨H.core.mem (recA k p jr + 3 * k + 1), H.core.mem (recA k p jr + 3 * k + 2)⟩ := by
  have hc : (pairSupport (pairOf n k (Dseq k n jr))).card ≤ k := by
    rw [card_pairOf (Dseq_inRange k n hn jr) hv]; exact s_le (Dseq_inRange k n hn jr)
  obtain ⟨j0, hj0, hv0, hq0, hd⟩ := decode_V hn H p
    (fun j => ⟨H.core.mem (recA k p j + 3 * k + 1), H.core.mem (recA k p j + 3 * k + 2)⟩) hout hcnt hrec _ hc
    (fun j _ _ _ => ⟨rfl, rfl⟩)
  have : j0 = jr := Dseq_inj k n hn j0 jr hj0 hjr
    (code_unique _ _ (Dseq_inRange k n hn j0) hv0 (Dseq_inRange k n hn jr) hv hq0)
  rw [hd, this]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
/-- `CInv` only reads pointer cells below `300`, integer cells at nonnegative addresses and real
cells `1, 2, 3` -/
lemma CInv.frame {Prm : RParams} {s s' : MState} (h : CInv n k Prm s)
    (hp : ∀ q, q < 300 → s'.core.ptrs q = s.core.ptrs q) (hi : ∀ z, 0 ≤ z → s'.intMem z = s.intMem z)
    (hm1 : s'.core.mem 1 = s.core.mem 1) (hm2 : s'.core.mem 2 = s.core.mem 2)
    (hm3 : s'.core.mem 3 = s.core.mem 3) : CInv n k Prm s' := by
  have p12 : s'.core.ptrs 12 = s.core.ptrs 12 := hp 12 (by norm_num)
  refine ⟨by rw [hp 0 (by norm_num)]; exact h.p0, by rw [hp 10 (by norm_num)]; exact h.p10,
    by rw [hp 11 (by norm_num)]; exact h.p11, by rw [hp 14 (by norm_num)]; exact h.p14,
    by rw [hp 18 (by norm_num)]; exact h.p18, by rw [hp 43 (by norm_num)]; exact h.p43,
    by rw [hp 45 (by norm_num)]; exact h.p45, by rw [hp 46 (by norm_num)]; exact h.p46,
    by rw [hp 47 (by norm_num)]; exact h.p47, ?_, ?_, ?_, by rw [p12]; exact h.p12,
    by rw [hm1]; exact h.m1, by rw [hm2]; exact h.m2, by rw [hm3]; exact h.m3,
    by rw [hi 1 (by norm_num)]; exact h.i1, h.hT, h.K_eq⟩
  · intro x y
    rw [hi _ (by positivity), hi _ (by positivity)]; exact h.tab x y
  · intro j hj i hi'
    rw [p12, hi _ (by have := h.p12; unfold recA; positivity)]; exact h.recs j hj i hi'
  · rw [p12, hi _ (by have := h.p12; omega)]; exact h.cnt
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma pj_det_f {P : Program} {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : ¬ t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) :
    DetRun P 1 (setpc t a) (setpc (tick t) (a + 1)) := by
  have hf' : P[(setpc t a).core.pc]? = some (.core (.pjle x y tg)) := by simpa using hf
  have h := DetRun.single hf' trivial (by simpa using hout)
  rwa [pjle_f' hf' hc] at h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma UPD13_wf : UPD13.WF := by
  simp [UPD13, updBody13, sq, Stmt2.WF, Plain, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu,
    rdi, skp, p2r]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma tau_eq (j : ℕ) : (1 / 4 : ℝ) * (1 / 2) ^ j = (1 / 2 ^ j : ℝ) / 4 := by
  rw [one_div_pow]; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma card_sup_of (hn : 1 ≤ n) (jr : ℕ) (hv : validD k (Dseq k n jr)) (h2 : (pairOf n k (Dseq k n jr)).2 = 0) :
    (support (pairOf n k (Dseq k n jr)).1).card ≤ k := by
  have hc : (pairSupport (pairOf n k (Dseq k n jr))).card ≤ k := by
    rw [card_pairOf (Dseq_inRange k n hn jr) hv]; exact s_le (Dseq_inRange k n hn jr)
  have : support (0 : Pauli n) = ∅ := by ext i; simp [support]
  unfold pairSupport at hc; rw [h2, this, Finset.union_empty] at hc; exact hc
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma hamVec_pair (x : HIdx n k → ℂ) (P : Pauli n × Pauli n) (h2 : P.2 = 0) (h1 : P.1 ≠ 0)
    (hc : (support P.1).card ≤ k) : hamVec x P = x ⟨P.1, h1, hc⟩ := by
  unfold hamVec; rw [dif_pos ⟨h2, h1, hc⟩]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma pair_eta (P : Pauli n × Pauli n) (h2 : P.2 = 0) : ((P.1, 0) : Pauli n × Pauli n) = P := by
  rw [← h2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
/-- the update block after a round: Algorithm 5's step `x ← Round_(ε_j/4)(x − F̂)` -/
theorem post_round (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (Prm : RParams) (θ : ℝ) (E0 : Idx n k → ℂ)
    (D0 : List ℝ) (T : ℕ) (hT : Prm.T = T) (j : ℕ) (hj : j < T) (x : HIdx n k → ℂ) (V : MState)
    (hD : DInv hn d0 Prm θ E0 D0 j x V) (U : MState) (hU : RFacts (n := n) (k := k) Prm V U)
    (Fh : HIdx n k → ℂ) (hFh : Fh = fun P => decode n k U (P.1, 0))
    (x' : HIdx n k → ℂ) (hx' : x' = roundVec ((1 / 2 ^ j : ℝ) / 4) (x - Fh)) :
    ∃ m u, DetRun (prog13 k) m (resume (aU13 k) U) u ∧ m ≤ updCost (Kc k n) + 2 ∧
      ((j + 1 < T ∧ DInv hn d0 Prm θ E0 D0 (j + 1) x' u) ∨
       (j + 1 = T ∧ u.core.pc = aF13 k ∧ u.output = none ∧ u.durations = D0 ∧
        ∀ Q : HIdx n k, decode n k (haltSt u 12) (Q.1, 0) = x' Q)) := by
  classical
  set p := V.core.ptrs 12 with hp
  set K := Kc k n with hK
  have hp36 : 36 ≤ p := hD.C.p12
  set R := resume (aU13 k) U with hR
  have eR : setpc R (aU13 k) = R := rfl
  have R12 : R.core.ptrs 12 = p := hU.p12
  have Rneg : ∀ w, w ≤ p → R.core.mem w = V.core.mem w := hU.mem
  have hKpos : (-1 : ℤ) < recA k p K := by have := p_lt_recA (k := k) p K; omega
  have Rj : R.intMem (-1) = (j : ℤ) := by
    show U.intMem (-1) = _; rw [hU.int (-1) hKpos]; exact hD.ij
  have RT : R.intMem 1 = (T : ℤ) := by show U.intMem 1 = _; rw [hU.C.i1, hT]
  have Rτ : R.core.mem (-1) = 1 / 4 * (1 / 2) ^ j := by rw [Rneg (-1) (by omega)]; exact hD.mt
  have hrun := UPD13_run k K R p R12 hp36 hU.C.p14 hU.C.p18 (j : ℤ) (T : ℤ) _ Rj RT Rτ
  obtain ⟨u, m1, d1, hm1, i1, o1, du1, pf1, p309, p310, mt1, rec1, fr1⟩ :=
    stmt_det hrun (pl_UPD k) UPD13_wf rfl
  rw [eR] at d1
  have uo : u.output = none := by rw [o1]; rfl
  have u12 : u.core.ptrs 12 = p := by rw [pf1 12 (by norm_num)]; exact R12
  -- frame facts
  have hbk : ∀ jr : ℕ, bkA jr ≤ -2 := fun jr => by unfold bkA; omega
  have hrA : ∀ jr : ℕ, 36 < recA k p jr := recA_gt36 k p hp36
  have hτ0 : (0 : ℝ) ≤ 1 / 4 * (1 / 2) ^ j := by positivity
  -- decoding the round's output
  have hcntU : U.intMem p = K := by have := hU.C.cnt; rw [hU.p12] at this; exact this
  have hrecU : RecMem n k U.intMem p := by have := hU.C.recs; rw [hU.p12] at this; exact this
  have hdecU : ∀ jr < K, validD k (Dseq k n jr) → decode n k U (pairOf n k (Dseq k n jr)) =
      ⟨U.core.mem (recA k p jr + 3 * k + 1), U.core.mem (recA k p jr + 3 * k + 2)⟩ :=
    fun jr hjr hv => decode_rec hn U p hU.out hcntU hrecU jr hjr hv
  -- the new backup of a `(P, I)` record
  have hnew : ∀ jr < K, ∀ (hv : validD k (Dseq k n jr)) (h2 : (pairOf n k (Dseq k n jr)).2 = 0)
      (h1 : (pairOf n k (Dseq k n jr)).1 ≠ 0),
      thrRe (1 / 4 * (1 / 2) ^ j) (R.core.mem (bkA jr - 1) - R.core.mem (recA k p jr + 3 * k + 1))
          (R.core.mem (bkA jr - 2) - R.core.mem (recA k p jr + 3 * k + 2)) =
        (x' ⟨_, h1, card_sup_of hn jr hv h2⟩).re ∧
      thrIm (1 / 4 * (1 / 2) ^ j) (R.core.mem (bkA jr - 1) - R.core.mem (recA k p jr + 3 * k + 1))
          (R.core.mem (bkA jr - 2) - R.core.mem (recA k p jr + 3 * k + 2)) =
        (x' ⟨_, h1, card_sup_of hn jr hv h2⟩).im := by
    intro jr hjr hv h2 h1
    set Pj : HIdx n k := ⟨_, h1, card_sup_of hn jr hv h2⟩
    have eb := hD.bk jr hjr hv h2 h1
    rw [hamVec_pair x _ h2 h1 (card_sup_of hn jr hv h2)] at eb
    have ed := hdecU jr hjr hv
    have eF : Fh Pj = decode n k U (pairOf n k (Dseq k n jr)) := by
      rw [hFh]; show decode n k U ((pairOf n k (Dseq k n jr)).1, 0) = _; rw [pair_eta _ h2]
    have e1 : R.core.mem (bkA jr - 1) - R.core.mem (recA k p jr + 3 * k + 1) = ((x - Fh) Pj).re := by
      rw [Pi.sub_apply, Complex.sub_re, eF, ed, Rneg _ (by have := hbk jr; omega), eb.1]; rfl
    have e2 : R.core.mem (bkA jr - 2) - R.core.mem (recA k p jr + 3 * k + 2) = ((x - Fh) Pj).im := by
      rw [Pi.sub_apply, Complex.sub_im, eF, ed, Rneg _ (by have := hbk jr; omega), eb.2]; rfl
    rw [e1, e2, hx', tau_eq]
    exact thr_eq _ (by positivity) _
  -- the frame of the update for cells read by `Ehat` and `CInv`
  have hfr : ∀ z, z ≠ -1 → (z < -1 → False) → (∀ jr < K, z ≠ recA k p jr + 3 * k + 1 ∧
      z ≠ recA k p jr + 3 * k + 2) → u.core.mem z = R.core.mem z := by
    intro z hz1 hz2 hz3
    apply fr1 z hz1
    intro jr hjr
    have := hbk jr
    refine ⟨fun e => hz2 (by omega), fun e => hz2 (by omega), fun e => hz2 (by omega), (hz3 jr hjr).1,
      (hz3 jr hjr).2⟩
  have hfrE : ∀ jr < K, ∀ c : ℤ, 1 ≤ c → c ≤ 2 → u.core.mem (recA k p jr + c) = U.core.mem (recA k p jr + c) := by
    intro jr hjr c hc1 hc2
    apply hfr _ (by have := hrA jr; omega) (fun h => by have := hrA jr; omega)
    intro jr' _
    constructor
    · intro e
      have := (recA_inj (k := k) p jr jr' c (3 * k + 1) (by omega) (by omega) (by omega) (by omega)
        (by linarith)).2
      omega
    · intro e
      have := (recA_inj (k := k) p jr jr' c (3 * k + 2) (by omega) (by omega) (by omega) (by omega)
        (by linarith)).2
      omega
  have hm123 : ∀ z : ℤ, 1 ≤ z → z ≤ 3 → u.core.mem z = U.core.mem z := by
    intro z h1 h3
    apply hfr z (by omega) (fun h => by omega)
    intro jr _; have := hrA jr; constructor <;> intro e <;> omega
  have hCu : ∀ u' : MState, u'.core.ptrs = u.core.ptrs → u'.intMem = u.intMem → u'.core.mem = u.core.mem →
      CInv n k Prm u' := by
    intro u' e1 e2 e3
    refine CInv.frame hU.C (fun q hq => ?_) (fun z hz => ?_) ?_ ?_ ?_
    · rw [e1, pf1 q hq]; rfl
    · rw [e2, i1, Function.update_of_ne (by omega)]; rfl
    · rw [e3, hm123 1 (by norm_num) (by norm_num)]
    · rw [e3, hm123 2 (by norm_num) (by norm_num)]
    · rw [e3, hm123 3 (by norm_num) (by norm_num)]
  have dL := pl_UPDj k
  rcases Nat.lt_or_ge (j + 1) T with hlt | hge
  · -- next round
    have c1 : ¬ u.core.ptrs 310 ≤ u.core.ptrs 309 := by rw [p310, p309]; push_cast; omega
    have d2 := pj_det_f dL.1 c1 uo
    have d3 := pj_det (P := prog13 k) (t := tick u) dL.2.1 le_rfl uo
    refine ⟨_, _, (d1.trans d2).trans d3, by omega, Or.inl ⟨hlt, ?_⟩⟩
    set u2 := setpc (tick (tick u)) aR with hu2
    have u2m : u2.core.mem = u.core.mem := rfl
    have u2p : u2.core.ptrs = u.core.ptrs := rfl
    have u2i : u2.intMem = u.intMem := rfl
    have u212 : u2.core.ptrs 12 = p := u12
    refine ⟨rfl, uo, hCu u2 u2p u2i u2m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u2i, i1]; simp
    · rw [u2m, mt1, pow_succ]; ring
    · intro jr hjr hv
      rw [u2m, (rec1 jr hjr).1, Rneg _ (by have := hbk jr; omega)]; exact hD.fac jr hjr hv
    · intro jr hjr hv h2 h1
      rw [u2m, (rec1 jr hjr).2.1, (rec1 jr hjr).2.2.1, hamVec_pair x' _ h2 h1 (card_sup_of hn jr hv h2)]
      exact hnew jr hjr hv h2 h1
    · intro jr hjr hv
      rw [u2m, u212, (rec1 jr hjr).2.2.2.1, (rec1 jr hjr).2.2.2.2]
      have hf : (if ((T : ℤ) ≤ (j : ℤ) + 1) then (1 : ℝ) else R.core.mem (bkA jr)) =
          if (pairOf n k (Dseq k n jr)).2 = 0 ∧ (pairOf n k (Dseq k n jr)).1 ≠ 0 then 2 else 0 := by
        rw [if_neg (by omega), Rneg _ (by have := hbk jr; omega)]; exact hD.fac jr hjr hv
      rw [hf]
      by_cases hc : (pairOf n k (Dseq k n jr)).2 = 0 ∧ (pairOf n k (Dseq k n jr)).1 ≠ 0
      · rw [if_pos hc]
        obtain ⟨n1, n2⟩ := hnew jr hjr hv hc.1 hc.2
        rw [n1, n2]
        unfold hv2
        rw [hamVec_pair x' _ hc.1 hc.2 (card_sup_of hn jr hv hc.1)]
        simp; constructor <;> ring
      · rw [if_neg hc]
        unfold hv2
        rw [hamVec_eq_zero_of (fun h => hc ⟨h.1, h.2.1⟩)]
        simp
    · intro jr hjr hv hp1
      have e : Ehat k u2 jr = Ehat k V jr := by
        rw [← hU.eh jr hjr]
        unfold Ehat
        rw [u2m, u212, hU.p12, hfrE jr hjr 1 le_rfl (by norm_num), hfrE jr hjr 2 (by norm_num) le_rfl]
      rw [e]; exact hD.E jr hjr hv hp1
    · show u.durations = D0
      rw [du1]; show U.durations = D0; rw [hU.dur]; exact hD.dur
  · -- last round
    have hjT : j + 1 = T := by omega
    have c1 : u.core.ptrs 310 ≤ u.core.ptrs 309 := by rw [p310, p309]; push_cast; omega
    have d2 := pj_det dL.1 c1 uo
    refine ⟨_, _, d1.trans d2, by omega, Or.inr ⟨hjT, rfl, uo, ?_, ?_⟩⟩
    · show u.durations = D0
      rw [du1]; show U.durations = D0; rw [hU.dur]; exact hD.dur
    · intro Q
      obtain ⟨H, hH⟩ : ∃ H, haltSt (setpc (tick u) (aF13 k)) 12 = H := ⟨_, rfl⟩
      rw [hH]
      have Hout : H.output = some p := by
        rw [← hH]; show some (u.core.ptrs 12) = some p; rw [u12]
      have Hint : H.intMem = u.intMem := by rw [← hH]; rfl
      have Hmem : H.core.mem = u.core.mem := by rw [← hH]; rfl
      have Hp : H.core.ptrs = u.core.ptrs := by rw [← hH]; rfl
      have H12 : H.core.ptrs 12 = p := by rw [Hp, u12]
      have hCH : CInv n k Prm H := hCu H Hp Hint Hmem
      have hcnt : H.intMem p = K := by have := hCH.cnt; rw [H12] at this; exact this
      have hrec : RecMem n k H.intMem p := by
        have := hCH.recs; rw [H12] at this; exact this
      have hQc : (pairSupport ((Q.1, 0) : Pauli n × Pauli n)).card ≤ k := by
        have : support (0 : Pauli n) = ∅ := by ext i; simp [support]
        unfold pairSupport; rw [this, Finset.union_empty]; exact Q.2.2
      obtain ⟨j0, hj0, hv0, hq0, hd0⟩ := decode_V hn H p
        (fun j => ⟨H.core.mem (recA k p j + 3 * k + 1), H.core.mem (recA k p j + 3 * k + 2)⟩) Hout hcnt hrec
        _ hQc (fun j _ _ _ => ⟨rfl, rfl⟩)
      rw [hd0]
      have h2 : (pairOf n k (Dseq k n j0)).2 = 0 := by rw [hq0]
      have h1 : (pairOf n k (Dseq k n j0)).1 ≠ 0 := by rw [hq0]; exact Q.2.1
      have eQ : (⟨_, h1, card_sup_of hn j0 hv0 h2⟩ : HIdx n k) = Q := by
        apply Subtype.ext; show (pairOf n k (Dseq k n j0)).1 = Q.1; rw [hq0]
      obtain ⟨n1, n2⟩ := hnew j0 hj0 hv0 h2 h1
      rw [eQ] at n1 n2
      apply Complex.ext
      · show H.core.mem _ = _
        rw [Hmem, (rec1 j0 hj0).2.2.2.1, if_pos (by omega), mul_one, n1]
      · show H.core.mem _ = _
        rw [Hmem, (rec1 j0 hj0).2.2.2.2, if_pos (by omega), mul_one, n2]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (Prm : RParams) (θ : ℝ) (E0 : Idx n k → ℂ)
    (D0 : List ℝ) (T : ℕ) (hT : Prm.T = T) (j : ℕ) (hj : j < T) (x : HIdx n k → ℂ) (V : MState)
    (hD : DInv hn d0 Prm θ E0 D0 j x V) (U : MState) (hU : RFacts (n := n) (k := k) Prm V U)
    (Fh : HIdx n k → ℂ) (hFh : Fh = fun P => decode n k U (P.1, 0))
    (x' : HIdx n k → ℂ) (hx' : x' = roundVec ((1 / 2 ^ j : ℝ) / 4) (x - Fh)),
    ∃ m u, DetRun (prog13 k) m (resume (aU13 k) U) u ∧ m ≤ updCost (Kc k n) + 2 ∧
      ((j + 1 < T ∧ DInv hn d0 Prm θ E0 D0 (j + 1) x' u) ∨
       (j + 1 = T ∧ u.core.pc = aF13 k ∧ u.output = none ∧ u.durations = D0 ∧
        ∀ Q : HIdx n k, decode n k (haltSt u 12) (Q.1, 0) = x' Q)) :=
  @LindbladStructLearn.Mach.B.post_round
end LindbladStructLearn.Mach.B
