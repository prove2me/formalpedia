-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.RC_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:14:58.116033+00:00
-- url     : https://prove2.me/submissions/1411b6e7-8378-466f-a1fb-9db9735849dd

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
lemma Stmt.exec_fin (st : Stmt) (h : st.NoLoop) (s : MState) : Exec st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec.ins i s h
  | seq a b iha ihb => exact Exec.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt.fin Stmt.steps
    split_ifs with hc
    · exact Exec.iteT hc (iha h.1 _)
    · exact Exec.iteF hc (ihb h.2 _)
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
lemma Stmt2.exec_fin (st : Stmt2) (h : st.NoLoop) (s : MState) : Exec2 st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec2.ins i s h
  | seq a b iha ihb => exact Exec2.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteT hc (iha h.1 _)
    · exact Exec2.iteF hc (ihb h.2 _)
  | iteR r a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteRT hc (iha h.1 _)
    · exact Exec2.iteRF hc (ihb h.2 _)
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
lemma Runs.fin {st : Stmt2} (h : st.NoLoop) (s : MState) :
    Runs st s (fun s' => s' = st.fin s) (st.steps s) :=
  ⟨st.fin s, st.steps s, st.exec_fin h s, le_rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.of_fin {st : Stmt2} (h : st.NoLoop) {s : MState} {Q : MState → Prop} {c : ℕ}
    (hQ : Q (st.fin s)) (hc : st.steps s ≤ c) : Runs st s Q c :=
  (Runs.fin h s).mono (fun s' e => e ▸ hQ) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ite_t {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : s.core.ptrs x ≤ s.core.ptrs y) (ha : Runs a (tick s) Q c) : Runs (.ite x y a b) s Q (c + 1) := by
  obtain ⟨s1, m, he, hm, hq⟩ := ha
  exact ⟨s1, m + 1, Exec2.iteT hc he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ite_f {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : ¬ s.core.ptrs x ≤ s.core.ptrs y) (hb : Runs b (tick s) (fun s' => Q (tick s')) c) :
    Runs (.ite x y a b) s Q (c + 2) := by
  obtain ⟨s1, m, he, hm, hq⟩ := hb
  exact ⟨tick s1, m + 2, Exec2.iteF hc he, by omega, hq⟩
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
/-- counting loop `loop x y b` with `p_x = N` and counter `p_y = j` -/
lemma Runs.forLoop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (N cost : ℕ)
    (hc : ∀ j s, Inv j s → s.core.ptrs x = N ∧ s.core.ptrs y = j)
    (hstep : ∀ j < N, ∀ s, Inv j s → Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv N sT ∧ s' = tick sT) (N * (cost + 2) + 1) := by
  refine Runs.loop Inv N cost (fun j hj s hs => ⟨?_, hstep j hj s hs⟩) (fun s hs => ?_) s h0
  · obtain ⟨h1, h2⟩ := hc j s hs; rw [h1, h2]; push_cast; omega
  · obtain ⟨h1, h2⟩ := hc N s hs; rw [h1, h2]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_seq {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q c) : Runs (.seq (.ins i) b) s Q (c + 1) := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', 1 + m, Exec2.seq (Exec2.ins i s hp) he, by omega, hq⟩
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
lemma Runs.seq_le {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c2 c : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R c2) (hc : c1 + c2 ≤ c) : Runs (.seq a b) s R c :=
  (Runs.seq ha hb).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_one {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ} (h : Q (ains i s))
    (hc : 1 ≤ c) : Runs (.ins i) s Q c := (Runs.ins hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt2.steps_le_msteps (st : Stmt2) (s : MState) : st.steps s ≤ st.msteps := by
  induction st generalizing s with
  | ins i => simp [Stmt2.steps, Stmt2.msteps]
  | seq a b iha ihb => simp only [Stmt2.steps, Stmt2.msteps]; exact Nat.add_le_add (iha s) (ihb _)
  | loop x y b ih => simp [Stmt2.steps, Stmt2.msteps]
  | ite x y a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
  | iteR r a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- loop rule with iteration-dependent costs -/
lemma Runs.loopV {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T : ℕ) (cost : ℕ → ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) (cost j))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT)
      (∑ j ∈ Finset.range T, (cost j + 2) + 1) := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT)
        (∑ i ∈ Finset.range r, (cost (j + i) + 2) + 1) by
    have := H T 0 (by ring) s h0; simpa using this
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨tick s, 1, Exec2.loopDone (hend s hs), by simp, s, hs, rfl⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', he, hm', hT⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, Exec2.loopStep hc hb he, ?_, hT⟩
    rw [Finset.sum_range_succ']
    have : ∑ i ∈ Finset.range r, (cost (j + (i + 1)) + 2) = ∑ i ∈ Finset.range r, (cost (j + 1 + i) + 2) := by
      refine Finset.sum_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by ring]
    rw [this]; simp only [add_zero]; omega
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_pred {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q (c - 1)) (hc : 1 ≤ c) : Runs (.seq (.ins i) b) s Q c :=
  (Runs.ins_seq hp h).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq_pred {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R (c - c1)) (hc : c1 ≤ c) : Runs (.seq a b) s R c :=
  (Runs.seq ha hb).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.last {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ} (h : Q (ains i s))
    (hc : 1 ≤ c) : Runs (.ins i) s Q c := (Runs.ins hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma rabs_fin (d a z : ℕ) (s : MState) (hz : s.core.regs z = 0) :
    (rabs d a z).fin s = ⟨⟨s.core.pc, Function.update s.core.regs d |s.core.regs a|, s.core.ptrs, s.core.mem⟩,
      s.intMem, s.output, s.durations, s.work + (if s.core.regs a ≤ 0 then 2 else 3)⟩ := by
  by_cases h : s.core.regs a ≤ 0
  · simp [rabs, Stmt2.fin, rsu, h, hz, abs_of_nonpos h]
  · simp [rabs, Stmt2.fin, rad, h, hz, abs_of_pos (not_le.mp h)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma stride_lt {a a' c c' K : ℤ} (h : a < a') (hc : c < K) (hc' : 0 ≤ c') (hK : 0 ≤ K) :
    a * K + c < a' * K + c' := by
  have : (a + 1) * K ≤ a' * K := mul_le_mul_of_nonneg_right (by omega) hK
  linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma stride_ne {a a' c c' K : ℤ} (h : a ≠ a') (hc : 0 ≤ c) (hc1 : c < K) (hc' : 0 ≤ c') (hc1' : c' < K) :
    a * K + c ≠ a' * K + c' := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ne_of_lt (stride_lt h hc1 hc' (by omega))
  · exact ne_of_gt (stride_lt h hc1' hc (by omega))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma stride_lt' {a c K n : ℤ} (ha : a < n) (hc : c < K) (hK : 0 ≤ K) : a * K + c < n * K := by
  have : (a + 1) * K ≤ n * K := mul_le_mul_of_nonneg_right (by omega) hK
  linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.CW
open scoped BigOperators
lemma cum_mono (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {a b : ℕ} (h : a ≤ b) : cum w a ≤ cum w b := by
  unfold cum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) (fun i _ _ => hw i)
end LindbladStructLearn.Mach.CW
namespace LindbladStructLearn.Mach.CW
open scoped BigOperators
lemma cum_succ (w : ℕ → ℝ) (u : ℕ) : cum w (u + 1) = cum w u + w u := by
  unfold cum; rw [Finset.sum_range_succ]
end LindbladStructLearn.Mach.CW
namespace LindbladStructLearn.Mach.CW
open scoped BigOperators
/-- the filter is the prefix `range (ucnt)` -/
lemma ucnt_iff (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (N : ℕ) (x : ℝ) (u : ℕ) (hu : u < N) :
    cum w (u + 1) ≤ x ↔ u < ucnt w N x := by
  classical
  constructor
  · intro h
    unfold ucnt
    have hsub : Finset.range (u + 1) ⊆ (Finset.range N).filter (fun u => cum w (u + 1) ≤ x) := by
      intro v hv
      rw [Finset.mem_range] at hv
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (cum_mono w hw (by omega)).trans h⟩
    have := Finset.card_le_card hsub
    simp at this; omega
  · intro h
    by_contra hc
    unfold ucnt at h
    have hsub : (Finset.range N).filter (fun u => cum w (u + 1) ≤ x) ⊆ Finset.range u := by
      intro v hv
      rw [Finset.mem_filter, Finset.mem_range] at hv
      rw [Finset.mem_range]
      by_contra hvu
      exact hc ((cum_mono w hw (by omega)).trans hv.2)
    have := Finset.card_le_card hsub
    simp at this; omega
end LindbladStructLearn.Mach.CW
namespace LindbladStructLearn.Mach.CW
open scoped BigOperators
lemma ucnt_le (w : ℕ → ℝ) (N : ℕ) (x : ℝ) : ucnt w N x ≤ N := by
  unfold ucnt; exact (Finset.card_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.CW
namespace LindbladStructLearn.Mach.CW
open scoped BigOperators
lemma ucnt_mono (w : ℕ → ℝ) (N : ℕ) {x y : ℝ} (h : x ≤ y) : ucnt w N x ≤ ucnt w N y := by
  unfold ucnt
  apply Finset.card_le_card
  intro v hv
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hv.2.trans h⟩
end LindbladStructLearn.Mach.CW
namespace LindbladStructLearn.Mach.CW
open scoped BigOperators
lemma cum_congr {w w' : ℕ → ℝ} {u : ℕ} (h : ∀ i < u, w i = w' i) : cum w u = cum w' u := by
  unfold cum; exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi)
end LindbladStructLearn.Mach.CW
namespace LindbladStructLearn.Mach.CW
open scoped BigOperators
lemma ucnt_congr {w w' : ℕ → ℝ} {N : ℕ} (h : ∀ i < N, w i = w' i) (x : ℝ) : ucnt w N x = ucnt w' N x := by
  unfold ucnt
  congr 1
  apply Finset.filter_congr
  intro u hu
  rw [Finset.mem_range] at hu
  rw [cum_congr (fun i hi => h i (by omega))]
end LindbladStructLearn.Mach.CW
namespace LindbladStructLearn.Mach.CW
open scoped BigOperators
lemma cellU_congr {w w' : ℕ → ℝ} {N : ℕ} (h : ∀ i < N, w i = w' i) (nc c : ℕ) :
    cellU w N nc c = cellU w' N nc c := by
  unfold cellU; rw [cum_congr h, ucnt_congr h]
end LindbladStructLearn.Mach.CW
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma wrec_nonneg (k : ℕ) (rm : ℤ → ℝ) (a : ℤ) : 0 ≤ wrec k rm a := by unfold wrec; positivity
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma wget_fin (k : ℕ) (t : MState) (h18 : t.core.ptrs 18 = 3 * k + 3) (h25 : t.core.regs 25 = 0) :
    let u := wget.fin t
    let a := t.intMem (t.core.ptrs 91)
    u.intMem = t.intMem ∧ u.core.mem = t.core.mem ∧ u.output = t.output ∧ u.durations = t.durations ∧
    u.core.ptrs = Function.update (Function.update t.core.ptrs 92 a) 93 (a + 3 * k + 2) ∧
    (∀ q, q ≠ 20 → q ≠ 21 → q ≠ 22 → q ≠ 23 → q ≠ 34 → u.core.regs q = t.core.regs q) ∧
    u.core.regs 34 = wrec k t.core.mem a ∧ wget.steps t ≤ 16 := by
  intro u a
  have key : ∀ (d a' z : ℕ) (s : MState), s.core.regs z = 0 → (rabs d a' z).fin s =
      ⟨⟨s.core.pc, Function.update s.core.regs d |s.core.regs a'|, s.core.ptrs, s.core.mem⟩,
        s.intMem, s.output, s.durations, s.work + (if s.core.regs a' ≤ 0 then 2 else 3)⟩ :=
    fun d a' z s hz => rabs_fin d a' z s hz
  have keys : ∀ (d a' z : ℕ) (s : MState), (rabs d a' z).steps s ≤ 3 := by
    intro d a' z s
    simp only [rabs, rsu, rad, Stmt2.steps]; split_ifs <;> simp
  simp only [u, wget, sq, Stmt2.fin, ild, pad, pde, rld, pin, rad, ains_iload, ains_padd, ains_pdec, ains_load,
    ains_pinc, ains_add, tick_eq]
  rw [key 22 20 25 _ (by simp [Function.update_apply, h25])]
  rw [key 23 21 25 _ (by simp [Function.update_apply, h25])]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun q a1 a2 a3 a4 a5 => ?_, ?_, ?_⟩
  · funext q; simp only [Function.update_apply, h18]
    split_ifs <;> first | rfl | omega | (subst_vars; ring1) | (simp only [a]; ring1)
  · simp [Function.update_apply, a1, a2, a3, a4, a5]
  · simp only [Function.update_apply, h18, ↓reduceIte, Nat.reduceEqDiff, wrec, a]
    congr 2 <;> ring_nf
  · simp only [wget, sq, Stmt2.steps]
    have := keys 22 20 25 (((rld 21 93).fin (((pin 93).fin (((rld 20 93).fin (((pde 93).fin (((pde 93).fin
      (((pad 93 92 18).fin ((ild 92 91).fin t)))))))))))))
    have := keys 23 21 25 ((rabs 22 20 25).fin (((rld 21 93).fin (((pin 93).fin (((rld 20 93).fin (((pde 93).fin
      (((pde 93).fin (((pad 93 92 18).fin ((ild 92 91).fin t))))))))))))))
    simp only [ild, pad, pde, rld, pin, rad, Stmt2.steps] at *
    omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma wget_noLoop : wget.NoLoop := by
  simp [wget, rabs, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma W_loop (k N : ℕ) (t : MState) (h83 : t.core.ptrs 83 = N) (h88 : t.core.ptrs 88 = 0)
    (h30 : t.core.regs 30 = 0) (h18 : t.core.ptrs 18 = 3 * k + 3) (h25 : t.core.regs 25 = 0) :
    Runs (.loop 83 88 Wbody) t (fun v => v.intMem = t.intMem ∧ v.core.mem = t.core.mem ∧ v.output = t.output ∧
      v.durations = t.durations ∧ (∀ q, q ≠ 88 → q ≠ 91 → q ≠ 92 → q ≠ 93 → v.core.ptrs q = t.core.ptrs q) ∧
      v.core.ptrs 88 = N ∧
      (∀ q, q ≠ 20 → q ≠ 21 → q ≠ 22 → q ≠ 23 → q ≠ 30 → q ≠ 34 → v.core.regs q = t.core.regs q) ∧
      v.core.regs 30 = ∑ u ∈ Finset.range N, wrec k t.core.mem (t.intMem (t.core.ptrs 84 + u))) (N * 21 + 1) := by
  let Inv : ℕ → MState → Prop := fun i v => v.intMem = t.intMem ∧ v.core.mem = t.core.mem ∧
      v.output = t.output ∧ v.durations = t.durations ∧
      (∀ q, q ≠ 88 → q ≠ 91 → q ≠ 92 → q ≠ 93 → v.core.ptrs q = t.core.ptrs q) ∧ v.core.ptrs 88 = i ∧
      (∀ q, q ≠ 20 → q ≠ 21 → q ≠ 22 → q ≠ 23 → q ≠ 30 → q ≠ 34 → v.core.regs q = t.core.regs q) ∧
      v.core.regs 30 = ∑ u ∈ Finset.range i, wrec k t.core.mem (t.intMem (t.core.ptrs 84 + u))
  refine (Runs.forLoop (x := 83) (y := 88) Inv N 19
    (fun i v hv => ⟨by rw [hv.2.2.2.2.1 83 (by decide) (by decide) (by decide) (by decide)]; exact h83,
      hv.2.2.2.2.2.1⟩)
    (fun i hi v hv => ?_) t ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, h88, fun _ _ _ _ _ _ _ => rfl,
      by simp [h30]⟩).mono (fun w ⟨sT, hT, e⟩ => by subst e; exact hT) (le_of_eq (by ring))
  obtain ⟨vi, vm, vo, vd, vp, v88, vr, v30⟩ := hv
  have hNL : Wbody.NoLoop := by simp [Wbody, sq, Stmt2.NoLoop, Plain, wget_noLoop]
  refine Runs.of_fin hNL ?_ ?_
  · -- state after `pad 91 84 88`
    set v1 := ains (.pointerAdd 91 84 88) (tick v) with hv1
    have g := wget_fin k v1 (by simp [hv1, vp 18 (by decide) (by decide) (by decide) (by decide), h18])
      (by simp [hv1, vr 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h25])
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, -⟩ := g
    have e : Wbody.fin (tick v) = (pin 88).fin ((rad 30 30 34).fin (wget.fin v1)) := rfl
    rw [e]
    set w := wget.fin v1 with hw
    simp only [rad, pin, Stmt2.fin, ains_add, ains_pinc, tick_eq]
    refine ⟨g1.trans vi, g2.trans vm, g3.trans vo, g4.trans vd, fun q a1 a2 a3 a4 => ?_, ?_,
      fun q a1 a2 a3 a4 a5 a6 => ?_, ?_⟩
    · simp only [Function.update_apply, if_neg a1, g5, if_neg a4, if_neg a3]
      simp [hv1, Function.update_apply, a2, vp q a1 a2 a3 a4]
    · simp [Function.update_apply, g5, hv1, v88]
    · simp only [Function.update_apply, if_neg a5, if_neg a6]
      rw [g6 q a1 a2 a3 a4 a6]; simp [hv1, vr q a1 a2 a3 a4 a5 a6]
    · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
      rw [g6 30 (by decide) (by decide) (by decide) (by decide) (by decide), g7]
      simp only [hv1, ains_padd, tick_eq, Function.update_apply, ↓reduceIte, v30]
      rw [Finset.sum_range_succ, vi, vm, vp 84 (by decide) (by decide) (by decide) (by decide), v88]
  · have g := wget_fin k ((Stmt2.ins (Instr.pointerAdd 91 84 88)).fin (tick v))
      (by simp [Stmt2.fin, vp 18 (by decide) (by decide) (by decide) (by decide), h18])
      (by simp [Stmt2.fin, vr 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h25])
    have g8 := g.2.2.2.2.2.2.2
    simp only [Wbody, sq, Stmt2.steps, pad, rad, pin]
    omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma nbits_spec (N : ℕ) : N ≤ 2 ^ nbits N := Nat.find_spec (⟨N, Nat.lt_two_pow_self.le⟩ : ∃ b, N ≤ 2 ^ b)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma nbits_min (N : ℕ) {i : ℕ} (h : i < nbits N) : 2 ^ i < N := by
  have := Nat.find_min (⟨N, Nat.lt_two_pow_self.le⟩ : ∃ b, N ≤ 2 ^ b) h
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma B_loop (N : ℕ) (t : MState) (h83 : t.core.ptrs 83 = N) (h85 : t.core.ptrs 85 = 1) (h86 : t.core.ptrs 86 = 0) :
    Runs (.loop 83 85 Bbody) t (fun v => v.intMem = t.intMem ∧ v.core.mem = t.core.mem ∧ v.output = t.output ∧
      v.durations = t.durations ∧ v.core.regs = t.core.regs ∧
      (∀ q, q ≠ 85 → q ≠ 86 → v.core.ptrs q = t.core.ptrs q) ∧
      v.core.ptrs 85 = 2 ^ nbits N ∧ v.core.ptrs 86 = nbits N) (nbits N * 4 + 1) := by
  let Inv : ℕ → MState → Prop := fun i v => v.intMem = t.intMem ∧ v.core.mem = t.core.mem ∧
      v.output = t.output ∧ v.durations = t.durations ∧ v.core.regs = t.core.regs ∧
      (∀ q, q ≠ 85 → q ≠ 86 → v.core.ptrs q = t.core.ptrs q) ∧ v.core.ptrs 85 = 2 ^ i ∧ v.core.ptrs 86 = i
  refine (Runs.loop (x := 83) (y := 85) Inv (nbits N) 2 (fun i hi v hv => ⟨?_, ?_⟩) (fun v hv => ?_) t
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, by simp [h85], by simp [h86]⟩).mono
    (fun w ⟨sT, hT, e⟩ => by subst e; exact hT) (le_of_eq (by ring))
  · obtain ⟨-, -, -, -, -, vp, v85, -⟩ := hv
    rw [vp 83 (by decide) (by decide), h83, v85]
    have := nbits_min N hi
    exact_mod_cast not_le.2 this
  · obtain ⟨vi, vm, vo, vd, vr, vp, v85, v86⟩ := hv
    refine Runs.of_fin (by simp [Bbody, sq, Stmt2.NoLoop, Plain]) ?_ (by simp [Bbody, sq, Stmt2.steps])
    simp only [Bbody, sq, Stmt2.fin, pad, pin, ains_padd, ains_pinc, tick_eq]
    refine ⟨vi, vm, vo, vd, vr, fun q a1 a2 => ?_, ?_, ?_⟩
    · simp [Function.update_apply, a1, a2, vp q a1 a2]
    · simp [Function.update_apply, v85, pow_succ]; ring
    · simp [Function.update_apply, v86]
  · obtain ⟨-, -, -, -, -, vp, v85, -⟩ := hv
    rw [vp 83 (by decide) (by decide), h83, v85]
    exact_mod_cast nbits_spec N
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma advFlag_noLoop : advFlag.NoLoop := by
  simp [advFlag, sq, Stmt2.NoLoop, Plain, wget_noLoop]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 2000000 in
open Classical in
lemma advFlag_fin (k : ℕ) (v : MState) (h18 : v.core.ptrs 18 = 3 * k + 3) (h25 : v.core.regs 25 = 0)
    (N u : ℕ) (h83 : v.core.ptrs 83 = N) (h88 : v.core.ptrs 88 = u) :
    let w := advFlag.fin v
    let wu := wrec k v.core.mem (v.intMem (v.core.ptrs 84 + u))
    w.intMem = v.intMem ∧ w.core.mem = v.core.mem ∧ w.output = v.output ∧ w.durations = v.durations ∧
    (∀ q, q ≠ 90 → q ≠ 91 → q ≠ 92 → q ≠ 93 → w.core.ptrs q = v.core.ptrs q) ∧
    (∀ q, q ≠ 20 → q ≠ 21 → q ≠ 22 → q ≠ 23 → q ≠ 34 → q ≠ 35 → w.core.regs q = v.core.regs q) ∧
    w.core.ptrs 90 = (if u < N ∧ v.core.regs 32 + wu ≤ v.core.regs 33 then 1 else 0) ∧
    (u < N → w.core.regs 34 = wu) ∧ advFlag.steps v ≤ 24 := by
  intro w wu
  by_cases hu : u < N
  · have c : ¬ v.core.ptrs 83 ≤ v.core.ptrs 88 := by rw [h83, h88]; exact_mod_cast not_le.2 hu
    set v1 := ains (.pointerAdd 91 84 88) (tick v) with hv1
    have g := wget_fin k v1 (by simp [hv1, h18]) (by simp [hv1, h25])
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := g
    have e : advFlag.fin v = tick ((Stmt2.iteR 35 (ps 90 1) (ps 90 0)).fin
        ((rsu 35 35 33).fin ((rad 35 32 34).fin (wget.fin v1)))) := by
      rw [advFlag, Stmt2.fin, if_neg c]; rfl
    have hiter : ∀ s', (Stmt2.iteR 35 (ps 90 1) (ps 90 0)).steps s' ≤ 3 := by
      intro s'; simp only [Stmt2.steps, ps]; split_ifs <;> simp
    have hwu : (wget.fin v1).core.regs 34 = wu := by
      rw [g7]; simp [hv1, Function.update_apply, h88, wu]
    set x := wget.fin v1 with hx
    have r32 : x.core.regs 32 = v.core.regs 32 := by
      rw [g6 32 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hv1]
    have r33 : x.core.regs 33 = v.core.regs 33 := by
      rw [g6 33 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hv1]
    by_cases hc : v.core.regs 32 + wu ≤ v.core.regs 33
    · have cR : ((rsu 35 35 33).fin ((rad 35 32 34).fin x)).core.regs 35 ≤ 0 := by
        simp [Stmt2.fin, Function.update_apply, r32, r33, hwu]; linarith
      refine ⟨?_, ?_, ?_, ?_, fun q a1 a2 a3 a4 => ?_, fun q a1 a2 a3 a4 a5 a6 => ?_, ?_, fun _ => ?_, ?_⟩
      all_goals first
        | (simp only [w, e]; simp only [Stmt2.fin, if_pos cR]; simp [Stmt2.fin, g1, g2, g3, g4, hv1]; done)
        | skip
      · simp only [w, e]; simp only [Stmt2.fin, if_pos cR]
        simp [Stmt2.fin, Function.update_apply, a1, g5, a3, a4, hv1, a2]
      · simp only [w, e]; simp only [Stmt2.fin, if_pos cR]
        simp [Stmt2.fin, Function.update_apply, a5, a6, g6 q a1 a2 a3 a4 a5, hv1]
      · simp only [w, e]; simp only [Stmt2.fin, if_pos cR]; simp [Stmt2.fin, hu, hc]
      · simp only [w, e]; simp only [Stmt2.fin, if_pos cR]; simp [Stmt2.fin, Function.update_apply, hwu]
      · exact (Stmt2.steps_le_msteps _ _).trans (by simp [advFlag, wget, rabs, sq, Stmt2.msteps])
    · have cR : ¬ ((rsu 35 35 33).fin ((rad 35 32 34).fin x)).core.regs 35 ≤ 0 := by
        rw [not_le]; simp [Stmt2.fin, Function.update_apply, r32, r33, hwu]; push Not at hc; linarith
      refine ⟨?_, ?_, ?_, ?_, fun q a1 a2 a3 a4 => ?_, fun q a1 a2 a3 a4 a5 a6 => ?_, ?_, fun _ => ?_, ?_⟩
      all_goals first
        | (simp only [w, e]; simp only [Stmt2.fin, if_neg cR]; simp [Stmt2.fin, g1, g2, g3, g4, hv1]; done)
        | skip
      · simp only [w, e]; simp only [Stmt2.fin, if_neg cR]
        simp [Stmt2.fin, Function.update_apply, a1, g5, a3, a4, hv1, a2]
      · simp only [w, e]; simp only [Stmt2.fin, if_neg cR]
        simp [Stmt2.fin, Function.update_apply, a5, a6, g6 q a1 a2 a3 a4 a5, hv1]
      · simp only [w, e]; simp only [Stmt2.fin, if_neg cR]; simp [Stmt2.fin, hu, hc]
      · simp only [w, e]; simp only [Stmt2.fin, if_neg cR]; simp [Stmt2.fin, Function.update_apply, hwu]
      · exact (Stmt2.steps_le_msteps _ _).trans (by simp [advFlag, wget, rabs, sq, Stmt2.msteps])
  · have c : v.core.ptrs 83 ≤ v.core.ptrs 88 := by rw [h83, h88]; exact_mod_cast not_lt.1 hu
    have e : advFlag.fin v = ains (.core (.pset 90 0)) (tick v) := by rw [advFlag, Stmt2.fin, if_pos c]; rfl
    refine ⟨?_, ?_, ?_, ?_, fun q a1 a2 a3 a4 => ?_, fun q a1 a2 a3 a4 a5 a6 => ?_, ?_, fun h => absurd h hu, ?_⟩
    all_goals first | (simp only [w, e]; simp [Function.update_apply, *]; done) | skip
    · exact (Stmt2.steps_le_msteps _ _).trans (by simp [advFlag, wget, rabs, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma flag_eq (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (N u : ℕ) (x c : ℝ) (hc : c = cum w u) :
    (u < N ∧ c + w u ≤ x) ↔ u < ucnt w N x := by
  constructor
  · rintro ⟨h1, h2⟩; rw [← ucnt_iff w hw N x u h1, cum_succ, ← hc]; exact h2
  · intro h
    have hN : u < N := lt_of_lt_of_le h (ucnt_le w N x)
    exact ⟨hN, by rw [hc, ← cum_succ]; exact (ucnt_iff w hw N x u hN).2 h⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 2000000 in
open Classical in
lemma adv_loop (k N u0 : ℕ) (v : MState) (h18 : v.core.ptrs 18 = 3 * k + 3) (h25 : v.core.regs 25 = 0)
    (h10 : v.core.ptrs 10 = 0) (h83 : v.core.ptrs 83 = N) (h88 : v.core.ptrs 88 = u0)
    (h32 : v.core.regs 32 = cum (wsite k v) u0)
    (hu0 : u0 ≤ ucnt (wsite k v) N (v.core.regs 33))
    (h90 : v.core.ptrs 90 = if u0 < ucnt (wsite k v) N (v.core.regs 33) then 1 else 0)
    (h34 : u0 < N → v.core.regs 34 = wsite k v u0) :
    Runs (.loop 90 10 advBody) v (fun x => x.intMem = v.intMem ∧ x.core.mem = v.core.mem ∧
      x.output = v.output ∧ x.durations = v.durations ∧
      (∀ q, q ≠ 88 → q ≠ 90 → q ≠ 91 → q ≠ 92 → q ≠ 93 → x.core.ptrs q = v.core.ptrs q) ∧
      (∀ q, q ≠ 20 → q ≠ 21 → q ≠ 22 → q ≠ 23 → q ≠ 32 → q ≠ 34 → q ≠ 35 → x.core.regs q = v.core.regs q) ∧
      x.core.ptrs 88 = ucnt (wsite k v) N (v.core.regs 33) ∧
      x.core.regs 32 = cum (wsite k v) (ucnt (wsite k v) N (v.core.regs 33)))
      ((ucnt (wsite k v) N (v.core.regs 33) - u0) * 28 + 1) := by
  set w := wsite k v with hwdef
  set tg := v.core.regs 33
  set U := ucnt w N tg
  have hw : ∀ i, 0 ≤ w i := fun i => wrec_nonneg _ _ _
  let Inv : ℕ → MState → Prop := fun i x => x.intMem = v.intMem ∧ x.core.mem = v.core.mem ∧
      x.output = v.output ∧ x.durations = v.durations ∧
      (∀ q, q ≠ 88 → q ≠ 90 → q ≠ 91 → q ≠ 92 → q ≠ 93 → x.core.ptrs q = v.core.ptrs q) ∧
      (∀ q, q ≠ 20 → q ≠ 21 → q ≠ 22 → q ≠ 23 → q ≠ 32 → q ≠ 34 → q ≠ 35 → x.core.regs q = v.core.regs q) ∧
      x.core.ptrs 88 = u0 + i ∧ x.core.regs 32 = cum w (u0 + i) ∧
      x.core.ptrs 90 = (if u0 + i < U then 1 else 0) ∧ (u0 + i < N → x.core.regs 34 = w (u0 + i))
  refine (Runs.loop (x := 90) (y := 10) Inv (U - u0) 26 (fun i hi x hx => ⟨?_, ?_⟩) (fun x hx => ?_) v
    ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, by simp [h88], by simp [h32],
      by simp [h90], fun h => by simpa using h34 h⟩).mono
    (fun y ⟨sT, hT, e⟩ => by
      subst e
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, -⟩ := hT
      refine ⟨a1, a2, a3, a4, a5, a6, ?_, ?_⟩
      · show sT.core.ptrs 88 = _
        rw [a7]; push_cast; congr 1; omega
      · show sT.core.regs 32 = _
        rw [a8]; congr 1; omega)
    (le_of_eq (by ring))
  · obtain ⟨-, -, -, -, xp, -, -, -, x90, -⟩ := hx
    rw [x90, if_pos (by omega), xp 10 (by decide) (by decide) (by decide) (by decide) (by decide), h10]
    norm_num
  · obtain ⟨xi, xm, xo, xd, xp, xr, x88, x32, x90, x34⟩ := hx
    have hlt : u0 + i < U := by omega
    have hN : u0 + i < N := lt_of_lt_of_le hlt (ucnt_le w N tg)
    -- state after `rad 32 32 34; pin 88`
    set y := ains (.core (.pinc 88)) (ains (.core (.add 32 32 34)) (tick x)) with hy
    have e : advBody.fin (tick x) = advFlag.fin y := rfl
    have g := advFlag_fin k y (by simp [hy, xp 18 (by decide) (by decide) (by decide) (by decide) (by decide), h18])
      (by simp [hy, xr 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h25])
      N (u0 + i + 1) (by simp [hy, xp 83 (by decide) (by decide) (by decide) (by decide) (by decide), h83])
      (by simp [hy, x88])
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := g
    have wy : wsite k y = w := by
      funext z; simp only [wsite, hwdef, hy]
      simp [xi, xm, xp 84 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have y32 : y.core.regs 32 = cum w (u0 + i + 1) := by
      simp [hy, Function.update_apply, x32, x34 hN, cum_succ]
    have y33 : y.core.regs 33 = tg := by
      simp [hy, Function.update_apply, xr 33 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; rfl
    have wu_eq : wrec k y.core.mem (y.intMem (y.core.ptrs 84 + ((u0 + i + 1 : ℕ) : ℤ))) = w (u0 + (i + 1)) := by
      rw [← wy]; simp only [wsite]; congr 3
    refine Runs.of_fin (by simp [advBody, sq, Stmt2.NoLoop, Plain, advFlag_noLoop]) ?_
      ((Stmt2.steps_le_msteps _ _).trans (by simp [advBody, advFlag, wget, rabs, sq, Stmt2.msteps]))
    rw [e]
    simp only [tick_eq]
    refine ⟨g1.trans xi, g2.trans xm, g3.trans xo, g4.trans xd, fun q a1 a2 a3 a4 a5 => ?_,
      fun q a1 a2 a3 a4 a5 a6 a7 => ?_, ?_, ?_, ?_, fun h => ?_⟩
    · rw [g5 q a2 a3 a4 a5]; simp [hy, Function.update_apply, a1, xp q a1 a2 a3 a4 a5]
    · rw [g6 q a1 a2 a3 a4 a6 a7]; simp [hy, Function.update_apply, a5, xr q a1 a2 a3 a4 a5 a6 a7]
    · rw [g5 88 (by decide) (by decide) (by decide) (by decide)]; simp [hy, x88]; ring
    · rw [g6 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y32]; congr 1
    · rw [g7, wu_eq, y33, y32]
      have fe := flag_eq w hw N (u0 + i + 1) tg _ rfl
      rw [show u0 + (i + 1) = u0 + i + 1 by ring]
      by_cases hh : u0 + i + 1 < U
      · rw [if_pos (fe.2 hh), if_pos hh]
      · rw [if_neg (fun h' => hh (fe.1 h')), if_neg hh]
    · rw [g8 (by omega), wu_eq]
  · obtain ⟨-, -, -, -, xp, -, -, -, x90, -⟩ := hx
    rw [x90, if_neg (by omega), xp 10 (by decide) (by decide) (by decide) (by decide) (by decide), h10]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma telescope (f : ℕ → ℕ) (hf : Monotone f) :
    ∀ T, ∑ c ∈ Finset.range T, (f c - (if c = 0 then 0 else f (c - 1))) = if T = 0 then 0 else f (T - 1) := by
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h; simp
    · have h1 : T ≠ 0 := by omega
      simp only [h1, if_false, show T + 1 ≠ 0 from by omega, Nat.add_sub_cancel]
      have := hf (show T - 1 ≤ T by omega)
      omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma ccntP_succ (w : ℕ → ℝ) (N nc c u : ℕ) :
    ccntP w N nc (c + 1) u = ccntP w N nc c u + (if cellU w N nc c = u then 1 else 0) := by
  classical
  unfold ccntP
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma cellBody_eq : cellBody = .seq advFlag (.seq (.loop 90 10 advBody) cellTail) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma cellTail_noLoop : cellTail.NoLoop := by simp [cellTail, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma cellTail_fin (x : MState) (N : ℕ) (u : ℕ) (h83 : x.core.ptrs 83 = N) (h88 : x.core.ptrs 88 = u) :
    let y := cellTail.fin x
    let L := x.core.ptrs 84
    let a := x.core.ptrs 76 + x.core.ptrs 89
    let ca := L + u + x.core.ptrs 77
    y.core.mem = x.core.mem ∧ y.output = x.output ∧ y.durations = x.durations ∧
    (∀ q, q ≠ 89 → q ≠ 94 → q ≠ 95 → q ≠ 96 → q ≠ 97 → y.core.ptrs q = x.core.ptrs q) ∧
    y.core.ptrs 89 = x.core.ptrs 89 + 1 ∧
    (∀ q, q ≠ 33 → y.core.regs q = x.core.regs q) ∧ y.core.regs 33 = x.core.regs 33 + x.core.regs 31 ∧
    (u < N → ca ≠ a → y.intMem = Function.update (Function.update x.intMem ca (x.intMem ca + 1)) a u) ∧
    (¬ u < N → y.intMem = Function.update x.intMem a (-1)) := by
  intro y L a ca
  by_cases hu : u < N
  · have c : ¬ x.core.ptrs 83 ≤ x.core.ptrs 88 := by rw [h83, h88]; exact_mod_cast not_le.2 hu
    have e : y = (pin 89).fin ((rad 33 33 31).fin ((ist 94 95).fin (tick ((sq [pcp 95 88, pad 96 84 88, pad 96 96 77,
        ild 97 96, pin 97, ist 96 97]).fin (tick ((pad 94 76 89).fin x)))))) := by
      simp only [y, cellTail, sq, Stmt2.fin]
      rw [if_neg (by simpa [Stmt2.fin, Function.update_apply] using c)]
    rw [e]
    simp only [sq, Stmt2.fin, pin, rad, ist, pad, pcp, ild, ains_pinc, ains_add, ains_istore, ains_padd,
      ains_pcopy, ains_iload, tick_eq]
    refine ⟨by trivial, by trivial, by trivial, fun q a1 a2 a3 a4 a5 => ?_, ?_, fun q a1 => ?_, ?_, fun _ hne => ?_,
      fun h => absurd hu h⟩
    · simp [Function.update_apply, a1, a2, a3, a4, a5]
    · simp [Function.update_apply]
    · simp [Function.update_apply, a1]
    · simp [Function.update_apply]
    · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, h88]
      rfl
  · have c : x.core.ptrs 83 ≤ x.core.ptrs 88 := by rw [h83, h88]; exact_mod_cast not_lt.1 hu
    have e : y = (pin 89).fin ((rad 33 33 31).fin ((ist 94 95).fin ((ps 95 (-1)).fin (tick ((pad 94 76 89).fin x))))) := by
      simp only [y, cellTail, sq, Stmt2.fin]
      rw [if_pos (by simpa [Stmt2.fin, Function.update_apply] using c)]
    rw [e]
    simp only [sq, Stmt2.fin, pin, rad, ist, pad, ps, ains_pinc, ains_add, ains_istore, ains_padd,
      ains_pset, tick_eq]
    refine ⟨by trivial, by trivial, by trivial, fun q a1 a2 a3 a4 a5 => ?_, ?_, fun q a1 => ?_, ?_,
      fun h => absurd h hu, fun _ => ?_⟩
    · simp [Function.update_apply, a1, a2, a3, a4, a5]
    · simp [Function.update_apply]
    · simp [Function.update_apply, a1]
    · simp [Function.update_apply]
    · simp [Function.update_apply, a]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma cellTail_steps (x : MState) : cellTail.steps x ≤ 12 :=
  (Stmt2.steps_le_msteps _ _).trans (by simp [cellTail, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma cellU_mono (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (N nc : ℕ) : Monotone (cellU w N nc) := by
  intro a b hab
  unfold cellU
  apply ucnt_mono
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast hab)
  exact div_nonneg (Finset.sum_nonneg fun i _ => hw i) (by positivity)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 4000000 in
lemma cell_step (k N nc : ℕ) (v : MState) (h83 : v.core.ptrs 83 = N) (h10 : v.core.ptrs 10 = 0)
    (h18 : v.core.ptrs 18 = 3 * k + 3) (h25 : v.core.regs 25 = 0)
    (hst : v.core.regs 31 = cum (wsite k v) N / nc)
    (hd1 : ∀ c < nc, ∀ u < N, v.core.ptrs 76 + c ≠ v.core.ptrs 84 + u + v.core.ptrs 77 ∧
      v.core.ptrs 76 + c ≠ v.core.ptrs 84 + u)
    (hd2 : ∀ u u' : ℕ, u < N → u' < N → v.core.ptrs 84 + u + v.core.ptrs 77 ≠ v.core.ptrs 84 + u')
    (c : ℕ) (hc : c < nc) (x : MState) (hx : cellInv k N nc v c x) :
    Runs cellBody (tick x) (fun y => cellInv k N nc v (c + 1) (tick y))
      (37 + 28 * (cellU (wsite k v) N nc c - pu (wsite k v) N nc c)) := by
  classical
  set w := wsite k v with hwdef
  have hw : ∀ i, 0 ≤ w i := fun i => wrec_nonneg _ _ _
  obtain ⟨xm, xo, xd, xp, xr, x89, x88, x32, x33, xC, xN, xZ⟩ := hx
  have xp' : ∀ q, q < 88 → x.core.ptrs q = v.core.ptrs q := fun q hq =>
    xp q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have xr' : ∀ q, q < 20 ∨ (23 < q ∧ q < 32) → x.core.regs q = v.core.regs q := fun q hq =>
    xr q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the weights seen from `x` agree below `N`
  have wx : ∀ z < N, wsite k x z = w z := by
    intro z hz; simp only [wsite, hwdef]
    rw [xm, xp' 84 (by decide), xZ _ (fun c' hc' => (hd1 c' (by omega) z hz).2.symm)
      (fun u hu => (hd2 u z hu hz).symm)]
  set U := cellU w N nc c with hU
  set P := pu w N nc c with hP
  have hPU : P ≤ U := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · simp [hP, pu, h0]
    · simp only [hP, pu, if_neg (by omega : c ≠ 0)]; exact cellU_mono w hw N nc (by omega)
  have hUN : U ≤ N := ucnt_le _ _ _
  have hstep0 : 0 ≤ v.core.regs 31 := by rw [hst]; exact div_nonneg (Finset.sum_nonneg fun i _ => hw i) (by positivity)
  rw [cellBody_eq]
  -- the advance flag
  have tx18 : (tick x).core.ptrs 18 = 3 * k + 3 := by simp [xp' 18 (by decide), h18]
  have tx25 : (tick x).core.regs 25 = 0 := by simp [xr' 25 (by decide), h25]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := advFlag_fin k (tick x) tx18 tx25 N P
    (by simp [xp' 83 (by decide), h83]) (by simp [x88, hP])
  refine Runs.seq_le (Runs.fin advFlag_noLoop (tick x)) (fun x1 hx1 => ?_) (c2 := 13 + 28 * (U - P)) (by omega)
  subst hx1
  set x1 := advFlag.fin (tick x) with hx1
  have w1 : ∀ z < N, wsite k x1 z = w z := by
    intro z hz; rw [← wx z hz]; simp only [wsite]; rw [f1, f2, f5 84 (by decide) (by decide) (by decide) (by decide)]; rfl
  have x1r33 : x1.core.regs 33 = c * v.core.regs 31 := by
    rw [f6 33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact x33
  have hcU : U = ucnt (wsite k x1) N (x1.core.regs 33) := by
    rw [hU, cellU, ucnt_congr w1, x1r33, hst]
  have hwu : wrec k (tick x).core.mem ((tick x).intMem ((tick x).core.ptrs 84 + ↑P)) = w P ∨ ¬ P < N := by
    by_cases hPN : P < N
    · left; rw [← wx P hPN]; rfl
    · right; exact hPN
  have h32' : x1.core.regs 32 = cum (wsite k x1) P := by
    rw [f6 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    show x.core.regs 32 = _
    rw [x32, cum_congr (fun i hi => (w1 i (by omega)).symm)]
  have hU' : U = ucnt w N (↑c * v.core.regs 31) := by rw [hU, cellU, hst]
  have h90' : x1.core.ptrs 90 = if P < ucnt (wsite k x1) N (x1.core.regs 33) then 1 else 0 := by
    rw [f7, ← hcU]
    congr 1
    apply propext
    rw [hU', ← flag_eq w hw N P (c * v.core.regs 31) (cum w P) rfl]
    show (P < N ∧ x.core.regs 32 + _ ≤ x.core.regs 33) ↔ _
    rw [x32, x33]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rcases hwu with e | e
      · rw [e] at h2; exact h2
      · exact absurd h1 e
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rcases hwu with e | e
      · rw [e]; exact h2
      · exact absurd h1 e
  have hal := adv_loop k N P x1
    (by rw [f5 18 (by decide) (by decide) (by decide) (by decide)]; exact tx18)
    (by rw [f6 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact tx25)
    (by rw [f5 10 (by decide) (by decide) (by decide) (by decide)]; simp [xp' 10 (by decide), h10])
    (by rw [f5 83 (by decide) (by decide) (by decide) (by decide)]; simp [xp' 83 (by decide), h83])
    (by rw [f5 88 (by decide) (by decide) (by decide) (by decide)]; simp [x88, hP])
    h32' (by rw [← hcU]; exact hPU) h90'
    (fun hPN => by rw [f8 hPN, w1 P hPN]; rcases hwu with e | e
                   · exact e
                   · exact absurd hPN e)
  rw [← hcU] at hal
  refine Runs.seq_le hal (fun x2 hx2 => ?_) (c2 := 12) (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hx2
  have x2p : ∀ q, q < 88 → x2.core.ptrs q = v.core.ptrs q := fun q hq => by
    rw [a5 q (by omega) (by omega) (by omega) (by omega) (by omega),
      f5 q (by omega) (by omega) (by omega) (by omega)]; exact xp' q hq
  have x2r : ∀ q, q < 20 ∨ (23 < q ∧ q < 32) → x2.core.regs q = v.core.regs q := fun q hq => by
    rw [a6 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      f6 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact xr' q hq
  refine Runs.of_fin cellTail_noLoop ?_ (cellTail_steps x2)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := cellTail_fin x2 N U (by rw [x2p 83 (by decide)]; exact h83) a7
  have x2i : x2.intMem = x.intMem := a1.trans f1
  have x289 : x2.core.ptrs 89 = c := by
    rw [a5 89 (by decide) (by decide) (by decide) (by decide) (by decide), f5 89 (by decide) (by decide)
      (by decide) (by decide)]; simpa using x89
  have x233 : x2.core.regs 33 = c * v.core.regs 31 := by
    rw [a6 33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact x1r33
  have x231 : x2.core.regs 31 = v.core.regs 31 := x2r 31 (by omega)
  have e76 := x2p 76 (by decide)
  have e84 := x2p 84 (by decide)
  have e77 := x2p 77 (by decide)
  set y := cellTail.fin x2 with hy
  have yi_lt : U < N → y.intMem = Function.update (Function.update x2.intMem (v.core.ptrs 84 + U + v.core.ptrs 77)
      (x2.intMem (v.core.ptrs 84 + U + v.core.ptrs 77) + 1)) (v.core.ptrs 76 + c) U := by
    intro hUN'
    have := t8 hUN' (by rw [e84, e77, e76, x289]; exact (hd1 c hc U hUN').1.symm)
    rw [this, e84, e77, e76, x289]
  have yi_ge : ¬ U < N → y.intMem = Function.update x2.intMem (v.core.ptrs 76 + c) (-1) := by
    intro h; rw [t9 h, e76, x289]
  have key : cellInv k N nc v (c + 1) y := by
    refine ⟨t1.trans (a2.trans (f2.trans xm)), t2.trans (a3.trans (f3.trans xo)),
      t3.trans (a4.trans (f4.trans xd)), fun q q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 => ?_,
      fun q q1 q2 q3 q4 q5 q6 q7 q8 => ?_, ?_, ?_, ?_, ?_, fun c' hc' => ?_, fun u hu => ?_, fun z hz1 hz2 => ?_⟩
    · rw [t4 q q2 q7 q8 q9 q10, a5 q q1 q3 q4 q5 q6, f5 q q3 q4 q5 q6]
      exact xp q q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
    · rw [t6 q q6, a6 q q1 q2 q3 q4 q5 q7 q8, f6 q q1 q2 q3 q4 q7 q8]
      exact xr q q1 q2 q3 q4 q5 q6 q7 q8
    · rw [t5, x289]; push_cast; ring
    · rw [t4 88 (by decide) (by decide) (by decide) (by decide) (by decide), a7]
      simp [pu, hU]; rfl
    · rw [t6 32 (by decide), a8, cum_congr (fun i hi => w1 i (by omega))]
      simp [pu, hU]; rfl
    · rw [t7, x233, x231]; push_cast; ring
    · by_cases hUN' : U < N
      · rw [yi_lt hUN']
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
        · rw [Function.update_apply, if_neg (by omega), Function.update_apply,
            if_neg (hd1 c' (by omega) U hUN').1, x2i]
          exact xC c' h
        · subst h; rw [Function.update_apply, if_pos rfl]; unfold cellval; rw [← hwdef, ← hU, if_pos hUN']
      · rw [yi_ge hUN']
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
        · rw [Function.update_apply, if_neg (by omega), x2i]; exact xC c' h
        · subst h; rw [Function.update_apply, if_pos rfl]; unfold cellval; rw [← hwdef, ← hU, if_neg hUN']
    · rw [ccntP_succ]
      by_cases hUN' : U < N
      · rw [yi_lt hUN', Function.update_apply, if_neg (hd1 c hc u hu).1.symm, Function.update_apply]
        by_cases hu' : u = U
        · subst hu'
          rw [if_pos rfl, x2i, xN _ hu, if_pos hU.symm]
          push_cast; ring
        · rw [if_neg (by intro h; exact hu' (by omega)), x2i, xN u hu, if_neg (fun h => hu' (by rw [← h, hU]))]
          simp
      · rw [yi_ge hUN', Function.update_apply, if_neg (hd1 c hc u hu).1.symm, x2i, xN u hu,
          if_neg (fun h => hUN' (by rw [hU, h]; exact hu))]
        simp
    · have hza : z ≠ v.core.ptrs 76 + c := hz1 c (by omega)
      by_cases hUN' : U < N
      · rw [yi_lt hUN', Function.update_apply, if_neg hza, Function.update_apply, if_neg (hz2 U hUN'), x2i]
        exact xZ z (fun c' hc' => hz1 c' (by omega)) hz2
      · rw [yi_ge hUN', Function.update_apply, if_neg hza, x2i]
        exact xZ z (fun c' hc' => hz1 c' (by omega)) hz2
  exact key
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
lemma cell_loop (k N nc : ℕ) (v : MState) (h83 : v.core.ptrs 83 = N) (h87 : v.core.ptrs 87 = nc)
    (h10 : v.core.ptrs 10 = 0)
    (h18 : v.core.ptrs 18 = 3 * k + 3) (h25 : v.core.regs 25 = 0)
    (hst : v.core.regs 31 = cum (wsite k v) N / nc)
    (hd1 : ∀ c < nc, ∀ u < N, v.core.ptrs 76 + c ≠ v.core.ptrs 84 + u + v.core.ptrs 77 ∧
      v.core.ptrs 76 + c ≠ v.core.ptrs 84 + u)
    (hd2 : ∀ u u' : ℕ, u < N → u' < N → v.core.ptrs 84 + u + v.core.ptrs 77 ≠ v.core.ptrs 84 + u')
    (h89 : v.core.ptrs 89 = 0) (h88 : v.core.ptrs 88 = 0) (h32 : v.core.regs 32 = 0) (h33 : v.core.regs 33 = 0)
    (hCC : ∀ u < N, v.intMem (v.core.ptrs 84 + u + v.core.ptrs 77) = 0) :
    Runs (.loop 87 89 cellBody) v (fun y => ∃ sT, cellInv k N nc v nc sT ∧ y = tick sT) (39 * nc + 28 * N + 1) := by
  have hw : ∀ i, 0 ≤ wsite k v i := fun i => wrec_nonneg _ _ _
  refine (Runs.loopV (x := 87) (y := 89) (cellInv k N nc v) nc
    (fun c => 37 + 28 * (cellU (wsite k v) N nc c - pu (wsite k v) N nc c))
    (fun c hc x hx => ⟨?_, cell_step k N nc v h83 h10 h18 h25 hst hd1 hd2 c hc x hx⟩) (fun x hx => ?_) v ?_).mono
    (fun _ h => h) ?_
  · obtain ⟨-, -, -, xp, -, x89, -⟩ := hx
    rw [xp 87 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), h87, x89]
    exact_mod_cast not_le.2 hc
  · obtain ⟨-, -, -, xp, -, x89, -⟩ := hx
    rw [xp 87 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), h87, x89]
  · refine ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl, by simp [h89],
      by simp [h88, pu], by simp [h32, pu, cum], by simp [h33], fun c' hc' => absurd hc' (by omega),
      fun u hu => by simp [ccntP, hCC u hu], fun z _ _ => rfl⟩
  · have tel := telescope (cellU (wsite k v) N nc) (cellU_mono _ hw N nc) nc
    have hb : (if nc = 0 then 0 else cellU (wsite k v) N nc (nc - 1)) ≤ N := by
      split_ifs; · omega
      · exact ucnt_le _ _ _
    have e : ∑ j ∈ Finset.range nc, (37 + 28 * (cellU (wsite k v) N nc j - pu (wsite k v) N nc j) + 2) =
        39 * nc + 28 * ∑ c ∈ Finset.range nc, (cellU (wsite k v) N nc c -
          (if c = 0 then 0 else cellU (wsite k v) N nc (c - 1))) := by
      have : ∀ j, 37 + 28 * (cellU (wsite k v) N nc j - pu (wsite k v) N nc j) + 2 =
          39 + 28 * (cellU (wsite k v) N nc j - (if j = 0 then 0 else cellU (wsite k v) N nc (j - 1))) := by
        intro j; simp only [pu]; ring
      rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        Finset.mul_sum]
      simp; ring
    rw [e, tel]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma pt_loop (N : ℕ) (v : MState) (h83 : v.core.ptrs 83 = N) (h88 : v.core.ptrs 88 = 0) :
    Runs (.loop 83 88 ptBody) v (fun x => x.intMem = v.intMem ∧ x.output = v.output ∧ x.durations = v.durations ∧
      (∀ q, q ≠ 88 → q ≠ 96 → q ≠ 97 → q ≠ 98 → x.core.ptrs q = v.core.ptrs q) ∧ x.core.ptrs 88 = N ∧
      (∀ q, q ≠ 36 → q ≠ 37 → q ≠ 38 → q ≠ 40 → q ≠ 41 → x.core.regs q = v.core.regs q) ∧
      (∀ u < N, x.core.mem (v.core.ptrs 84 + u) = ptval v u) ∧
      (∀ z, (∀ u < N, z ≠ v.core.ptrs 84 + u) → x.core.mem z = v.core.mem z)) (N * 14 + 1) := by
  let Inv : ℕ → MState → Prop := fun i x => x.intMem = v.intMem ∧ x.output = v.output ∧
    x.durations = v.durations ∧
    (∀ q, q ≠ 88 → q ≠ 96 → q ≠ 97 → q ≠ 98 → x.core.ptrs q = v.core.ptrs q) ∧ x.core.ptrs 88 = i ∧
    (∀ q, q ≠ 36 → q ≠ 37 → q ≠ 38 → q ≠ 40 → q ≠ 41 → x.core.regs q = v.core.regs q) ∧
    (∀ u < i, x.core.mem (v.core.ptrs 84 + u) = ptval v u) ∧
    (∀ z, (∀ u < i, z ≠ v.core.ptrs 84 + u) → x.core.mem z = v.core.mem z)
  refine (Runs.forLoop (x := 83) (y := 88) Inv N 12
    (fun i x hx => ⟨by rw [hx.2.2.2.1 83 (by decide) (by decide) (by decide) (by decide)]; exact h83, hx.2.2.2.2.1⟩)
    (fun i hi x hx => ?_) v ⟨rfl, rfl, rfl, fun _ _ _ _ _ => rfl, h88, fun _ _ _ _ _ _ => rfl,
      fun u hu => absurd hu (by omega), fun _ _ => rfl⟩).mono (fun y ⟨sT, hT, e⟩ => by subst e; exact hT)
    (le_of_eq (by ring))
  obtain ⟨xi, xo, xd, xp, x88, xr, xM, xZ⟩ := hx
  refine Runs.of_fin (by simp [ptBody, sq, Stmt2.NoLoop, Plain]) ?_
    ((Stmt2.steps_le_msteps _ _).trans (by simp [ptBody, sq, Stmt2.msteps]))
  simp only [ptBody]
  simp only [LindbladStructLearn.Mach.Stmt2.fin, LindbladStructLearn.Mach.Stmt2.steps, LindbladStructLearn.Mach.B.sq,   LindbladStructLearn.Mach.B.ps, LindbladStructLearn.Mach.B.pcp, LindbladStructLearn.Mach.B.pin,   LindbladStructLearn.Mach.B.pde, LindbladStructLearn.Mach.B.pad, LindbladStructLearn.Mach.B.psb,   LindbladStructLearn.Mach.B.ild, LindbladStructLearn.Mach.B.ist, LindbladStructLearn.Mach.B.rld,   LindbladStructLearn.Mach.B.rst, LindbladStructLearn.Mach.B.rcn, LindbladStructLearn.Mach.B.rad,   LindbladStructLearn.Mach.B.rsu, LindbladStructLearn.Mach.B.rmu, LindbladStructLearn.Mach.B.rdi,   LindbladStructLearn.Mach.B.skp, LindbladStructLearn.Mach.B.p2r,   LindbladStructLearn.Mach.ains_pset, LindbladStructLearn.Mach.ains_pcopy, LindbladStructLearn.Mach.ains_pinc,   LindbladStructLearn.Mach.ains_pdec, LindbladStructLearn.Mach.ains_padd, LindbladStructLearn.Mach.ains_psub,   LindbladStructLearn.Mach.ains_iload, LindbladStructLearn.Mach.ains_istore, LindbladStructLearn.Mach.ains_load,   LindbladStructLearn.Mach.ains_store, LindbladStructLearn.Mach.ains_const, LindbladStructLearn.Mach.ains_add,   LindbladStructLearn.Mach.ains_sub, LindbladStructLearn.Mach.ains_mul, LindbladStructLearn.Mach.ains_div,   LindbladStructLearn.Mach.ains_p2r, LindbladStructLearn.Mach.tick_eq, Function.update_apply, ↓reduceIte,   Nat.reduceEqDiff]
  have p84 := xp 84 (by decide) (by decide) (by decide) (by decide)
  have p77 := xp 77 (by decide) (by decide) (by decide) (by decide)
  have p87 := xp 87 (by decide) (by decide) (by decide) (by decide)
  have p85 := xp 85 (by decide) (by decide) (by decide) (by decide)
  have r39 := xr 39 (by decide) (by decide) (by decide) (by decide) (by decide)
  have r42 := xr 42 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨xi, xo, xd, fun q a1 a2 a3 a4 => ?_, ?_, fun q a1 a2 a3 a4 a5 => ?_, fun u hu => ?_, fun z hz => ?_⟩
  · simp [a1, a2, a3, a4, xp q a1 a2 a3 a4]
  · simp [x88]
  · simp [a1, a2, a3, a4, a5, xr q a1 a2 a3 a4 a5]
  · dsimp only
    rw [Function.update_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | h
    · rw [if_neg (by rw [x88, p84]; omega)]; exact xM u h
    · subst h
      rw [if_pos (by rw [x88, p84])]
      simp [ptval, x88, p84, p77, p87, p85, r39, r42, xi]
  · dsimp only
    rw [Function.update_apply, if_neg (by rw [x88, p84]; exact hz i (by omega))]
    exact xZ z (fun u hu => hz u (by omega))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma siteRC_eq : siteRC = (.seq (ild 83 57) (.seq (ild 84 58) (.seq (rcn 30 0) (.seq (ps 88 0) (.seq (.loop 83 88 Wbody) (.seq (ps 85 1) (.seq (ps 86 0) (.seq (.loop 83 85 Bbody) (.seq (ist 59 86) (.seq (.ite 86 78 skp (pcp 78 86)) (.seq (pad 87 85 85) (.seq (pad 87 87 87) (.seq (pad 87 87 87) (.seq (ist 74 76) (.seq (p2r 37 87) (.seq (rdi 31 30 37) (.seq (ps 88 0) (.seq (rcn 32 0) (.seq (rcn 33 0) (.seq (ps 89 0) (.seq (.loop 87 89 cellBody) (.seq (pad 76 76 87) (.seq (ps 88 0) (.seq (.loop 83 88 ptBody) (.seq (pin 57) (.seq (pin 58) (.seq (pin 59) (.seq (pin 74) (pin 55))))))))))))))))))))))))))))) := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma RCSp_mem {q : ℕ} : q ∈ RCSp ↔ q = 55 ∨ q = 57 ∨ q = 58 ∨ q = 59 ∨ q = 74 ∨ q = 76 ∨ q = 78 ∨
    (83 ≤ q ∧ q ≤ 98) := by
  simp only [RCSp, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma RCSr_mem {q : ℕ} : q ∈ RCSr ↔ (20 ≤ q ∧ q ≤ 23) ∨ (30 ≤ q ∧ q ≤ 38) ∨ q = 40 ∨ q = 41 := by
  simp only [RCSr, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma celj_succ (v0 : MState) (j : ℕ) : celj v0 (j + 1) = celj v0 j + ncj v0 j := by
  unfold celj; rw [Finset.sum_range_succ]; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma celj_mono (v0 : MState) {a b : ℕ} (h : a ≤ b) : celj v0 a ≤ celj v0 b := by
  unfold celj
  have : ∑ i ∈ Finset.range a, (ncj v0 i : ℤ) ≤ ∑ i ∈ Finset.range b, (ncj v0 i : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) (fun i _ _ => by positivity)
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma maxbp_succ (v0 : MState) (j : ℕ) : maxbp v0 (j + 1) = max (maxbp v0 j) (bpj v0 j) := by
  unfold maxbp; rw [Finset.range_add_one, Finset.sup_insert]; exact max_comm _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 4000000 in
lemma siteRead_of (n k K : ℕ) (v0 : MState) (pre : RCPre n k K v0) (j : ℕ) (hj : j < n) (x : MState)
    (hx : rcInv k v0 j x) : SiteRead n k K v0 x j := by
  obtain ⟨xo, xd, xr, xp, x55, x57, x58, x59, x74, x76, x78, xB, xC, xN, xZ, xM, xMZ⟩ := hx
  have hK : (0 : ℤ) < K := by exact_mod_cast pre.Kpos
  have nK0 : 0 ≤ (n : ℤ) * K := by positivity
  have hL : ∀ j' < n, Lj v0 j' = v0.core.ptrs 54 + j' * K := pre.lb
  have hNK : ∀ j' < n, (Nj v0 j' : ℤ) ≤ K := by
    intro j' hj'; unfold Nj; have := pre.nc0 j' hj'; omega
  have q53 := pre.q53
  have q70 := pre.q70
  have q71 := pre.q71
  have q54 := pre.q54
  have q77 := pre.q77
  have q76 := pre.q76
  have hcel : v0.core.ptrs 54 + 2 * (n * K) ≤ v0.core.ptrs 76 := by rw [q76]; omega
  have hc0 : v0.core.ptrs 76 ≤ celj v0 j := by
    have := celj_mono v0 (Nat.zero_le j); unfold celj at this ⊢; simpa using this
  have hstr : ∀ j' < n, ∀ u : ℤ, 0 ≤ u → u < K → 0 ≤ (j' : ℤ) * K + u ∧ (j' : ℤ) * K + u < n * K := by
    intro j' hj' u u0 u1
    exact ⟨by positivity, stride_lt' (by exact_mod_cast hj') u1 hK.le⟩
  have hNC : ∀ z, v0.core.ptrs 52 ≤ z → z < v0.core.ptrs 54 → z < v0.core.ptrs 70 ∨ v0.core.ptrs 71 + n ≤ z →
      x.intMem z = v0.intMem z := by
    intro z h1 h2 h3
    apply xZ
    · omega
    · omega
    · omega
    · intro j' hj' u hu
      have := hstr j' (by omega) u (by omega) (by have := hNK j' (by omega); omega)
      rw [hL j' (by omega)]; omega
  refine ⟨?_, ?_, fun u hu => ?_, fun u hu => ?_, fun u hu d d0 d1 => ?_⟩
  · rw [hNC _ (by omega) (by omega) (Or.inl (by omega))]
    unfold Nj; have := pre.nc0 j hj; omega
  · rw [hNC _ (by omega) (by omega) (Or.inl (by omega))]
    rfl
  · apply xZ
    · rw [hL j hj]; have := hstr j hj u (by omega) (by have := hNK j hj; omega); omega
    · rw [hL j hj]; have := hstr j hj u (by omega) (by have := hNK j hj; omega); omega
    · have := hstr j hj u (by omega) (by have := hNK j hj; omega)
      rw [hL j hj]; omega
    · intro j' hj' u' hu'
      have h1 := hstr j' (by omega) u' (by omega) (by have := hNK j' (by omega); omega)
      have h2 := hstr j hj u (by omega) (by have := hNK j hj; omega)
      rw [hL j hj, hL j' (by omega)]; omega
  · rw [xZ]
    · exact pre.cc0 j hj u hu
    · rw [hL j hj]; have := hstr j hj u (by omega) (by have := hNK j hj; omega); omega
    · rw [hL j hj]; have := hstr j hj u (by omega) (by have := hNK j hj; omega); omega
    · have := hstr j hj u (by omega) (by have := hNK j hj; omega)
      rw [hL j hj]; omega
    · intro j' hj' u' hu'
      have h1 := hstr j' (by omega) u' (by omega) (by have := hNK j' (by omega); omega)
      have h2 := hstr j hj u (by omega) (by have := hNK j hj; omega)
      rw [hL j hj, hL j' (by omega), q77]
      intro h
      have : (j : ℤ) * K + u = j' * K + u' := by linarith
      have hjj : j ≠ j' := by omega
      exact stride_ne (by exact_mod_cast hjj) (by omega) (by have := hNK j hj; omega) (by omega)
        (by have := hNK j' (by omega); omega) this
  · apply xMZ
    intro j' hj' u' hu'
    have h1 := hstr j' (by omega) u' (by omega) (by have := hNK j' (by omega); omega)
    have hr := pre.recb j hj u hu
    rw [hL j' (by omega)]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 16000000 in
lemma siteRC_step (n k K : ℕ) (v0 : MState) (pre : RCPre n k K v0) (j : ℕ) (hj : j < n) (x : MState)
    (hx : rcInv k v0 j x) :
    Runs siteRC (tick x) (fun y => rcInv k v0 (j + 1) (tick y)) (siteCost (Nj v0 j) (bpj v0 j)) := by
  classical
  have rd := siteRead_of n k K v0 pre j hj x hx
  obtain ⟨xo, xd, xr, xp, x55, x57, x58, x59, x74, x76, x78, xB, xC, xN, xZ, xM, xMZ⟩ := hx
  set N := Nj v0 j with hN
  set bp := bpj v0 j with hbp
  have hbpN : bp = nbits N := rfl
  have xp' : ∀ q, q ∉ RCSp → (tick x).core.ptrs q = v0.core.ptrs q := xp
  have xr' : ∀ q, q ∉ RCSr → (tick x).core.regs q = v0.core.regs q := xr
  rw [siteRC_eq]
  refine Runs.ins_pred (i := .integerLoad 83 57) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .integerLoad 84 58) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .core (.const 30 0)) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .core (.pset 88 0)) trivial ?_ (by unfold siteCost; omega)
  set x4 := ains (.core (.pset 88 0)) (ains (.core (.const 30 0)) (ains (.integerLoad 84 58)
    (ains (.integerLoad 83 57) (tick x)))) with hx4
  have x4i : x4.intMem = x.intMem := rfl
  have x4m : x4.core.mem = x.core.mem := rfl
  have x483 : x4.core.ptrs 83 = N := by simp [hx4, x57, rd.nc]; rfl
  have x484 : x4.core.ptrs 84 = Lj v0 j := by simp [hx4, x58, rd.lb]
  have hW := W_loop k N x4 x483 (by simp [hx4]) (by simp [hx4])
    (by simp [hx4, xp 18 (by simp [RCSp_mem]), pre.p18]) (by simp [hx4, xr 25 (by simp [RCSr_mem]), pre.r25])
  refine Runs.seq_pred hW (fun x5 hx5 => ?_) (by unfold siteCost; omega)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := hx5
  have hWsum : x5.core.regs 30 = cum (wj k v0 j) N := by
    rw [w8]; unfold cum wj
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    simp only [wrec, x484, x4i, x4m, rd.lst u hu]
    rw [show v0.intMem (Lj v0 j + ↑u) + 3 * ↑k + 1 = v0.intMem (Lj v0 j + ↑u) + (3 * k + 1) by ring,
      show v0.intMem (Lj v0 j + ↑u) + 3 * ↑k + 2 = v0.intMem (Lj v0 j + ↑u) + (3 * k + 2) by ring,
      rd.val u hu _ (by omega) (by omega), rd.val u hu _ (by omega) (by omega)]
  -- frames of x5 relative to x
  have x5p : ∀ q, q ≠ 83 → q ≠ 84 → q ≠ 88 → q ≠ 91 → q ≠ 92 → q ≠ 93 → x5.core.ptrs q = x.core.ptrs q := by
    intro q a1 a2 a3 a4 a5 a6
    rw [w5 q a3 a4 a5 a6]; simp [hx4, Function.update_apply, a1, a2, a3]
  have x5r : ∀ q, q ∉ RCSr → x5.core.regs q = x.core.regs q := by
    intro q hq; rw [RCSr_mem] at hq
    rw [w7 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [hx4, Function.update_apply]
    omega
  have x583 : x5.core.ptrs 83 = N := by rw [w5 83 (by decide) (by decide) (by decide) (by decide), x483]
  have x584 : x5.core.ptrs 84 = Lj v0 j := by rw [w5 84 (by decide) (by decide) (by decide) (by decide), x484]
  refine Runs.ins_pred (i := .core (.pset 85 1)) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .core (.pset 86 0)) trivial ?_ (by unfold siteCost; omega)
  set x7 := ains (.core (.pset 86 0)) (ains (.core (.pset 85 1)) x5) with hx7
  have hB := B_loop N x7 (by simp [hx7, x583]) (by simp [hx7]) (by simp [hx7])
  refine Runs.seq_pred hB (fun x8 hx8 => ?_) (by unfold siteCost; omega)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hx8
  have x8p : ∀ q, q ≠ 85 → q ≠ 86 → x8.core.ptrs q = x5.core.ptrs q := by
    intro q a1 a2; rw [b6 q a1 a2]; simp [hx7, Function.update_apply, a1, a2]
  refine Runs.ins_pred (i := .integerStore 59 86) trivial ?_ (by unfold siteCost; omega)
  set x9 := ains (.integerStore 59 86) x8 with hx9
  have x8q : ∀ q, q ≠ 83 → q ≠ 84 → q ≠ 85 → q ≠ 86 → q ≠ 88 → q ≠ 91 → q ≠ 92 → q ≠ 93 →
      x8.core.ptrs q = x.core.ptrs q := fun q a1 a2 a3 a4 a5 a6 a7 a8 => by
    rw [x8p q a3 a4, x5p q a1 a2 a5 a6 a7 a8]
  have x859 : x8.core.ptrs 59 = v0.core.ptrs 70 + j := by rw [x8q 59 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide), x59]
  have x878 : x8.core.ptrs 78 = maxbp v0 j := by rw [x8q 78 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide), x78]
  have x9i : x9.intMem = Function.update x.intMem (v0.core.ptrs 70 + j) bp := by
    simp [hx9, x859, b8, hbpN, b1, hx7, w1, x4i]
  -- the maximum update
  let Q10 : MState → Prop := fun y => y.intMem = x9.intMem ∧ y.core.mem = x9.core.mem ∧
    y.core.regs = x9.core.regs ∧ y.output = x9.output ∧ y.durations = x9.durations ∧
    (∀ q, q ≠ 78 → y.core.ptrs q = x9.core.ptrs q) ∧ y.core.ptrs 78 = max (maxbp v0 j) bp
  refine Runs.seq_pred (Q := Q10) (c1 := 3) ?_ (fun x10 hx10 => ?_) (by unfold siteCost; omega)
  · by_cases hb : bp ≤ maxbp v0 j
    · have c : x9.core.ptrs 86 ≤ x9.core.ptrs 78 := by
        simp only [hx9, ains_istore]; rw [b8, x878]; exact_mod_cast hb
      refine (Runs.ite_t (c := 1) c (Runs.ins_one (i := .core (.pcopy 0 0)) trivial ?_ le_rfl)).mono
        (fun _ h => h) (by omega)
      simp only [ains_pcopy, tick_eq, Function.update_eq_self]
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun q _ => rfl, by simp [hx9, x878, max_eq_left hb]⟩
    · have c : ¬ x9.core.ptrs 86 ≤ x9.core.ptrs 78 := by
        simp only [hx9, ains_istore]; rw [b8, x878]; exact_mod_cast hb
      refine (Runs.ite_f (c := 1) c (Runs.ins_one (i := .core (.pcopy 78 86)) trivial ?_ le_rfl)).mono
        (fun _ h => h) (by omega)
      simp only [ains_pcopy, tick_eq]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun q hq => by simp [Function.update_apply, hq], ?_⟩
      have hle : maxbp v0 j ≤ nbits N := le_of_lt (not_le.1 hb)
      simp [hx9, b8, hbpN, hle]
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hx10
  -- facts about x10
  have x10q : ∀ q, q ≠ 78 → q ≠ 83 → q ≠ 84 → q ≠ 85 → q ≠ 86 → q ≠ 88 → q ≠ 91 → q ≠ 92 → q ≠ 93 →
      x10.core.ptrs q = x.core.ptrs q := fun q a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    rw [t6 q a0]; simp only [hx9, ains_istore]; exact x8q q a1 a2 a3 a4 a5 a6 a7 a8
  have x10_85 : x10.core.ptrs 85 = 2 ^ bp := by rw [t6 85 (by decide)]; simp [hx9, b7, hbpN]
  have x10_83 : x10.core.ptrs 83 = N := by rw [t6 83 (by decide)]; simp [hx9, x8p 83 (by decide) (by decide), x583]
  have x10_84 : x10.core.ptrs 84 = Lj v0 j := by rw [t6 84 (by decide)]; simp [hx9, x8p 84 (by decide) (by decide), x584]
  have x10_30 : x10.core.regs 30 = cum (wj k v0 j) N := by rw [t3]; simp [hx9, b5, hx7, hWsum]
  have x10r : ∀ q, q ∉ RCSr → x10.core.regs q = x.core.regs q := fun q hq => by
    rw [t3]; simp only [hx9, ains_istore]; rw [b5]; simp only [hx7, ains_pset]; exact x5r q hq
  have x10i : x10.intMem = Function.update x.intMem (v0.core.ptrs 70 + j) bp := by rw [t1, x9i]
  have x10m : x10.core.mem = x.core.mem := by
    rw [t2]; simp only [hx9, ains_istore]; rw [b2]; simp only [hx7, ains_pset]; rw [w2]; exact x4m
  refine Runs.ins_pred (i := .pointerAdd 87 85 85) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .pointerAdd 87 87 87) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .pointerAdd 87 87 87) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .integerStore 74 76) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .pointerReal 37 87) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .core (.div 31 30 37)) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .core (.pset 88 0)) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .core (.const 32 0)) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .core (.const 33 0)) trivial ?_ (by unfold siteCost; omega)
  refine Runs.ins_pred (i := .core (.pset 89 0)) trivial ?_ (by unfold siteCost; omega)
  set x20 := ains (.core (.pset 89 0)) (ains (.core (.const 33 0)) (ains (.core (.const 32 0))
    (ains (.core (.pset 88 0)) (ains (.core (.div 31 30 37)) (ains (.pointerReal 37 87)
    (ains (.integerStore 74 76) (ains (.pointerAdd 87 87 87) (ains (.pointerAdd 87 87 87)
    (ains (.pointerAdd 87 85 85) x10))))))))) with hx20
  set nc := ncj v0 j with hnc
  have x20_87 : x20.core.ptrs 87 = nc := by simp [hx20, x10_85, hnc, ncj, hbp]; ring
  have x20_83 : x20.core.ptrs 83 = N := by simp [hx20, x10_83]
  have x20_84 : x20.core.ptrs 84 = Lj v0 j := by simp [hx20, x10_84]
  have x20i : x20.intMem = Function.update (Function.update x.intMem (v0.core.ptrs 70 + j) bp)
      (v0.core.ptrs 71 + j) (celj v0 j) := by
    simp only [hx20, ains_pset, ains_const, ains_div, ains_p2r, ains_istore, ains_padd, Function.update_apply,
      ↓reduceIte, Nat.reduceEqDiff]
    rw [x10i, x10q 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), x74, x10q 76 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), x76]
  -- arithmetic facts about the layout
  have q53 := pre.q53
  have q70 := pre.q70
  have q71 := pre.q71
  have q54 := pre.q54
  have q77 := pre.q77
  have q76 := pre.q76
  have hK : (0 : ℤ) < K := by exact_mod_cast pre.Kpos
  have hNK : (N : ℤ) ≤ K := by simp only [hN, Nj]; have := pre.nc0 j hj; omega
  have hLj := pre.lb j hj
  have hjK : (j : ℤ) * K + K ≤ n * K := by
    have : ((j : ℤ) + 1) * K ≤ n * K := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hK.le
    linarith
  have hj0 : 0 ≤ (j : ℤ) * K := by positivity
  have hcelj : v0.core.ptrs 76 ≤ celj v0 j := by
    have := celj_mono v0 (Nat.zero_le j); unfold celj at this ⊢; simpa using this
  have x20p : ∀ q, q ≠ 78 → q ≠ 83 → q ≠ 84 → q ≠ 85 → q ≠ 86 → q ≠ 87 → q ≠ 88 → q ≠ 89 →
      q ≠ 91 → q ≠ 92 → q ≠ 93 → x20.core.ptrs q = x.core.ptrs q := by
    intro q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    simp only [hx20, ains_pset, ains_const, ains_div, ains_p2r, ains_istore, ains_padd, Function.update_apply,
      if_neg a6, if_neg a7, if_neg a8]
    exact x10q q a1 a2 a3 a4 a5 a7 a9 a10 a11
  have x20m : x20.core.mem = x.core.mem := by
    simp only [hx20, ains_pset, ains_const, ains_div, ains_p2r, ains_istore, ains_padd]
    exact x10m
  have wsx : ∀ u < N, wsite k x20 u = wj k v0 j u := by
    intro u hu
    simp only [wsite, wj, wrec, x20m, x20_84, x20i]
    rw [Function.update_apply, if_neg (by rw [hLj]; omega), Function.update_apply, if_neg (by rw [hLj]; omega),
      rd.lst u hu]
    rw [show v0.intMem (Lj v0 j + ↑u) + 3 * ↑k + 1 = v0.intMem (Lj v0 j + ↑u) + (3 * k + 1) by ring,
      show v0.intMem (Lj v0 j + ↑u) + 3 * ↑k + 2 = v0.intMem (Lj v0 j + ↑u) + (3 * k + 2) by ring,
      rd.val u hu _ (by omega) (by omega), rd.val u hu _ (by omega) (by omega)]
  have x20_31 : x20.core.regs 31 = cum (wsite k x20) N / nc := by
    rw [cum_congr (fun u hu => wsx u hu)]
    simp only [hx20, ains_pset, ains_const, ains_div, ains_p2r, ains_istore, ains_padd, Function.update_apply,
      ↓reduceIte, Nat.reduceEqDiff, x10_30, x10_85, hnc, ncj, hbp]
    push_cast; ring_nf
  have x20_77 : x20.core.ptrs 77 = n * K := by
    rw [x20p 77 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), xp 77 (by simp [RCSp_mem]), q77]
  have x20_76 : x20.core.ptrs 76 = celj v0 j := by
    rw [x20p 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x76]
  have hcl := cell_loop k N nc x20 x20_83 x20_87
    (by rw [x20p 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), xp 10 (by simp [RCSp_mem]), pre.p10])
    (by rw [x20p 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), xp 18 (by simp [RCSp_mem]), pre.p18])
    (by simp [hx20, Function.update_apply, x10r 25 (by simp [RCSr_mem]), xr 25 (by simp [RCSr_mem]), pre.r25])
    x20_31
    (fun c hc u hu => by rw [x20_76, x20_84, x20_77, hLj]; constructor <;> omega)
    (fun u u' hu hu' => by rw [x20_84, x20_77]; omega)
    (by simp [hx20]) (by simp [hx20]) (by simp [hx20]) (by simp [hx20])
    (fun u hu => by
      rw [x20_84, x20_77, x20i, Function.update_apply, if_neg (by rw [hLj]; omega), Function.update_apply,
        if_neg (by rw [hLj]; omega)]
      have := rd.cc u hu; rw [q77] at this; exact this)
  have hnc8 : nc = 8 * 2 ^ bp := rfl
  refine Runs.seq_pred hcl (fun x21 hx21 => ?_) (by unfold siteCost; rw [hnc8]; omega)
  obtain ⟨sT, hT, rfl⟩ := hx21
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, cC, cN, cZ⟩ := hT
  refine Runs.ins_pred (i := .pointerAdd 76 76 87) trivial ?_ (by unfold siteCost; rw [hnc8]; omega)
  refine Runs.ins_pred (i := .core (.pset 88 0)) trivial ?_ (by unfold siteCost; rw [hnc8]; omega)
  set x23 := ains (.core (.pset 88 0)) (ains (.pointerAdd 76 76 87) (tick sT)) with hx23
  have sTp : ∀ q, q < 88 ∨ 97 < q → sT.core.ptrs q = x20.core.ptrs q := fun q hq =>
    c4 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have x23_83 : x23.core.ptrs 83 = N := by simp [hx23, sTp 83 (by omega), x20_83]
  have hpt := pt_loop N x23 x23_83 (by simp [hx23])
  refine Runs.seq_pred hpt (fun x24 hx24 => ?_) (by unfold siteCost; rw [hnc8]; omega)
  obtain ⟨p1, p2, p3, p4, p5, p6, pM, pZ⟩ := hx24
  refine Runs.ins_pred (i := .core (.pinc 57)) trivial ?_ (by unfold siteCost; rw [hnc8]; omega)
  refine Runs.ins_pred (i := .core (.pinc 58)) trivial ?_ (by unfold siteCost; rw [hnc8]; omega)
  refine Runs.ins_pred (i := .core (.pinc 59)) trivial ?_ (by unfold siteCost; rw [hnc8]; omega)
  refine Runs.ins_pred (i := .core (.pinc 74)) trivial ?_ (by unfold siteCost; rw [hnc8]; omega)
  refine Runs.last (i := .core (.pinc 55)) trivial ?_ (by unfold siteCost; rw [hnc8]; omega)
  -- the final state
  have sTi : sT.intMem = x24.intMem := p1.symm
  have x23p : ∀ q, q ≠ 76 → q ≠ 88 → x23.core.ptrs q = sT.core.ptrs q := fun q a1 a2 => by
    simp [hx23, Function.update_apply, a1, a2]
  have x24p : ∀ q, q ≠ 76 → q ≠ 88 → q ≠ 96 → q ≠ 97 → q ≠ 98 → x24.core.ptrs q = sT.core.ptrs q :=
    fun q a1 a2 a3 a4 a5 => by rw [p4 q a2 a3 a4 a5, x23p q a1 a2]
  have x24_76 : x24.core.ptrs 76 = celj v0 (j + 1) := by
    rw [p4 76 (by decide) (by decide) (by decide) (by decide), celj_succ]
    simp [hx23, sTp 76 (by omega), sTp 87 (by omega), x20_76, x20_87]; rfl
  have xjoin : ∀ q, q ∉ RCSp → x24.core.ptrs q = x.core.ptrs q := by
    intro q hq; rw [RCSp_mem] at hq
    rw [x24p q (by omega) (by omega) (by omega) (by omega) (by omega), sTp q (by omega),
      x20p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)]
  have x24r : ∀ q, q ∉ RCSr → x24.core.regs q = x.core.regs q := by
    intro q hq; rw [RCSr_mem] at hq
    rw [p6 q (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [hx23, ains_pset, ains_padd, tick_eq]
    rw [c5 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [hx20, ains_pset, ains_const, ains_div, ains_p2r, ains_istore, ains_padd, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact x10r q (by rw [RCSr_mem]; omega)
  have hcu : ∀ c, cellU (wsite k x20) N nc c = cellU (wj k v0 j) N nc c := fun c => cellU_congr wsx nc c
  have hlen : ∀ j' < n, Lj v0 j' = v0.core.ptrs 54 + j' * K := pre.lb
  have hNK' : ∀ j' < n, (Nj v0 j' : ℤ) ≤ K := by
    intro j' hj'; unfold Nj; have := pre.nc0 j' hj'; omega
  have hjK' : ∀ j' < n, ∀ u : ℤ, 0 ≤ u → u < K → 0 ≤ (j' : ℤ) * K + u ∧ (j' : ℤ) * K + u < n * K := by
    intro j' hj' u u0 u1
    exact ⟨by positivity, stride_lt' (by exact_mod_cast hj') u1 hK.le⟩
  have hint : ∀ z, sT.intMem z = (Function.update (Function.update x.intMem (v0.core.ptrs 70 + j) bp)
      (v0.core.ptrs 71 + j) (celj v0 j)) z ∨ (celj v0 j ≤ z ∧ z < celj v0 j + nc) ∨
      (∃ u < N, z = Lj v0 j + u + v0.core.ptrs 77) := by
    intro z
    by_cases h1 : ∃ c' < nc, z = celj v0 j + c'
    · right; left; obtain ⟨c', hc', rfl⟩ := h1; constructor <;> omega
    · by_cases h2 : ∃ u < N, z = Lj v0 j + u + v0.core.ptrs 77
      · right; right; exact h2
      · left
        rw [cZ z (fun c' hc' => by rw [x20_76]; exact fun h => h1 ⟨c', hc', h⟩)
          (fun u hu => by rw [x20_84, x20_77, ← q77]; exact fun h => h2 ⟨u, hu, h⟩), x20i]
  have x20o : x20.output = x.output := by
    simp only [hx20, ains_pset, ains_const, ains_div, ains_p2r, ains_istore, ains_padd]
    rw [t4]; simp only [hx9, ains_istore]; rw [b3]; simp only [hx7, ains_pset]; rw [w3]; rfl
  have x20d : x20.durations = x.durations := by
    simp only [hx20, ains_pset, ains_const, ains_div, ains_p2r, ains_istore, ains_padd]
    rw [t5]; simp only [hx9, ains_istore]; rw [b4]; simp only [hx7, ains_pset]; rw [w4]; rfl
  have x24m : x24.core.mem = x.core.mem ∨ True := Or.inr trivial
  have x23m : x23.core.mem = x.core.mem := by simp only [hx23, ains_pset, ains_padd, tick_eq]; rw [c1, x20m]
  have hcel0 : v0.core.ptrs 54 + 2 * (n * K) ≤ v0.core.ptrs 76 := by rw [q76]; omega
  have x23_84' : x23.core.ptrs 84 = Lj v0 j := by simp [hx23, sTp 84 (by omega), x20_84]
  have hceljj : ∀ j' < j, celj v0 j' + ncj v0 j' ≤ celj v0 j := by
    intro j' hj'; rw [← celj_succ]; exact celj_mono v0 hj'
  unfold rcInv
  simp only [tick_eq, ains_pinc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p2]; simp only [hx23, ains_pset, ains_padd, tick_eq]; rw [c2, x20o]; exact xo
  · rw [p3]; simp only [hx23, ains_pset, ains_padd, tick_eq]; rw [c3, x20d]; exact xd
  · intro q hq; rw [x24r q hq]; exact xr q hq
  · intro q hq
    have hq' := hq; rw [RCSp_mem] at hq'
    simp only [Function.update_apply, if_neg (show q ≠ 55 by omega), if_neg (show q ≠ 74 by omega),
      if_neg (show q ≠ 59 by omega), if_neg (show q ≠ 58 by omega), if_neg (show q ≠ 57 by omega)]
    rw [xjoin q hq]; exact xp q hq
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [x24p 55 (by decide) (by decide) (by decide) (by decide) (by decide), sTp 55 (by omega), x20p 55 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x55]; push_cast; ring
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [x24p 57 (by decide) (by decide) (by decide) (by decide) (by decide), sTp 57 (by omega), x20p 57 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x57]; push_cast; ring
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [x24p 58 (by decide) (by decide) (by decide) (by decide) (by decide), sTp 58 (by omega), x20p 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x58]; push_cast; ring
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [x24p 59 (by decide) (by decide) (by decide) (by decide) (by decide), sTp 59 (by omega), x20p 59 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x59]; push_cast; ring
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [x24p 74 (by decide) (by decide) (by decide) (by decide) (by decide), sTp 74 (by omega), x20p 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x74]; push_cast; ring
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; exact x24_76
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]
    rw [x24p 78 (by decide) (by decide) (by decide) (by decide) (by decide), sTp 78 (by omega), maxbp_succ, ← t7]
    simp [hx20, Function.update_apply]
  · -- BPJ / CB entries
    intro j' hj'
    rw [← sTi]
    rcases hint (v0.core.ptrs 70 + j') with h | h | ⟨u, hu, h⟩
    · rcases hint (v0.core.ptrs 71 + j') with h' | h' | ⟨u', hu', h'⟩
      · rw [h, h']
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hl | he
        · simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact xB j' hl
        · subst he
          constructor
          · rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_pos rfl]
          · rw [Function.update_apply, if_pos rfl]
      · exfalso; have := h'.1; omega
      · exfalso; have := hjK' j hj u' (by omega) (by omega); rw [hLj] at h'; omega
    · exfalso; have := h.1; omega
    · exfalso; have := hjK' j hj u (by omega) (by omega); rw [hLj] at h; omega
  · -- CEL entries
    intro j' hj' c hc
    rw [← sTi]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hl | he
    · have hb := hceljj j' hl
      have hc0 := celj_mono v0 (Nat.zero_le j')
      unfold celj at hc0; simp at hc0
      have hcj : v0.core.ptrs 76 ≤ celj v0 j' := by unfold celj; simpa using hc0
      rcases hint (celj v0 j' + c) with h | h | ⟨u, hu, h⟩
      · rw [h]; simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega)]
        exact xC j' hl c hc
      · exfalso; have := h.1; omega
      · exfalso; have := hjK' j hj u (by omega) (by omega); rw [hLj] at h; omega
    · subst he
      rw [← x20_76, cC c hc]
      unfold cellval; rw [hcu]
  · -- CC entries
    intro j' hj' u hu
    rw [← sTi]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hl | he
    · have hNj := hNK' j' (by omega)
      have h1 := hjK' j' (by omega) u (by omega) (by omega)
      rcases hint (Lj v0 j' + u + v0.core.ptrs 77) with h | h | ⟨u', hu', h'⟩
      · rw [h]; simp only [Function.update_apply]
        rw [hlen j' (by omega)] at *
        rw [if_neg (by omega), if_neg (by omega)]
        have := xN j' hl u hu; rw [hlen j' (by omega)] at this; exact this
      · exfalso; have := h.1; rw [hlen j' (by omega)] at this; omega
      · exfalso
        have h2 := hjK' j hj u' (by omega) (by omega)
        rw [hlen j' (by omega), hLj] at h'
        have : (j' : ℤ) * K + u = j * K + u' := by linarith
        have hjj : j' ≠ j := by omega
        exact stride_ne (by exact_mod_cast hjj) (by omega) (by omega) (by omega) (by omega) this
    · subst he
      rw [show v0.core.ptrs 77 = x20.core.ptrs 77 by rw [x20_77, q77], ← x20_84, cN u hu]
      simp only [ccnt, ccntP, hcu]; rfl
  · -- frame
    intro z hz1 hz2 hz3 hz4
    rw [← sTi]
    rcases hint z with h | h | ⟨u, hu, h⟩
    · rw [h]; simp only [Function.update_apply]
      rw [if_neg (fun e => hz2 ⟨by omega, by omega⟩), if_neg (fun e => hz1 ⟨by omega, by omega⟩)]
      exact xZ z (fun h' => hz1 ⟨h'.1, by omega⟩) (fun h' => hz2 ⟨h'.1, by omega⟩)
        (fun h' => hz3 ⟨h'.1, by have := celj_mono v0 (Nat.le_add_right j 1); omega⟩)
        (fun j' hj' u hu => hz4 j' (by omega) u hu)
    · exfalso; apply hz3; rw [celj_succ]; constructor <;> omega
    · exfalso; exact hz4 j (by omega) u hu h
  · -- PT entries
    intro j' hj' u hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hl | he
    · have hNj := hNK' j' (by omega)
      have h1 := hjK' j' (by omega) u (by omega) (by omega)
      rw [pZ _ (fun u' hu' => by
        intro h
        have h2 := hjK' j hj u' (by omega) (by omega)
        rw [hlen j' (by omega)] at h; rw [x23_84', hLj] at h
        have : (j' : ℤ) * K + u = j * K + u' := by linarith
        have hjj : j' ≠ j := by omega
        exact stride_ne (by exact_mod_cast hjj) (by omega) (by omega) (by omega) (by omega) this), x23m]
      exact xM j' hl u hu
    · subst he
      rw [← x23_84']
      rw [pM u hu]
      unfold ptval ptv
      have e77 : x23.core.ptrs 77 = x20.core.ptrs 77 := by simp [hx23, sTp 77 (by omega)]
      have e87 : x23.core.ptrs 87 = nc := by simp [hx23, sTp 87 (by omega), x20_87]
      have e85 : x23.core.ptrs 85 = 2 ^ bp := by
        simp [hx23, sTp 85 (by omega), hx20, Function.update_apply, x10_85]
      have r39 : x23.core.regs 39 = 7 / 8 := by
        simp only [hx23, ains_pset, ains_padd, tick_eq]
        rw [c5 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp only [hx20, ains_pset, ains_const, ains_div, ains_p2r, ains_istore, ains_padd, Function.update_apply,
          ↓reduceIte, Nat.reduceEqDiff]
        rw [x10r 39 (by simp [RCSr_mem]), xr 39 (by simp [RCSr_mem]), pre.r39]
      have r42 : x23.core.regs 42 = 1 / 8 := by
        simp only [hx23, ains_pset, ains_padd, tick_eq]
        rw [c5 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp only [hx20, ains_pset, ains_const, ains_div, ains_p2r, ains_istore, ains_padd, Function.update_apply,
          ↓reduceIte, Nat.reduceEqDiff]
        rw [x10r 42 (by simp [RCSr_mem]), xr 42 (by simp [RCSr_mem]), pre.r42]
      have eC : x23.intMem (x23.core.ptrs 84 + u + x23.core.ptrs 77) = ccnt (wj k v0 j') (Nj v0 j') (ncj v0 j') u := by
        rw [x23_84', e77]
        show sT.intMem _ = _
        rw [← x20_84, cN u hu]; simp only [ccnt, ccntP, hcu]; rfl
      rw [eC, e87, e85, r39, r42]
      push_cast; ring
  · -- mem frame
    intro z hz
    rw [pZ _ (fun u hu => by rw [x23_84']; exact hz j (by omega) u hu), x23m]
    exact xMZ z (fun j' hj' u hu => hz j' (by omega) u hu)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
theorem RC_run (n k K : ℕ) (s : MState) (pre : RCPre n k K (rcStart s)) :
    Runs RC s (fun y => ∃ sT, rcInv k (rcStart s) n sT ∧ y = ains (.pointerAdd 79 78 43) (tick sT))
      (rcCost (rcStart s) n) := by
  have hstruct : RC = .seq (.ins (.core (.const 25 0))) (.seq (.ins (.core (.const 39 (7 / 8))))
      (.seq (.ins (.core (.const 42 (1 / 8)))) (.seq (.ins (.core (.pset 78 0))) (.seq (.ins (.core (.pset 55 0)))
      (.seq (.ins (.core (.pcopy 57 52))) (.seq (.ins (.core (.pcopy 58 53))) (.seq (.ins (.core (.pcopy 59 70)))
      (.seq (.ins (.core (.pcopy 74 71))) (.seq (.loop 0 55 siteRC) (.ins (.pointerAdd 79 78 43))))))))))) := rfl
  rw [hstruct]
  unfold rcCost
  refine Runs.ins_pred (i := .core (.const 25 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.const 39 (7 / 8))) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.const 42 (1 / 8))) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 78 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 55 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 57 52)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 58 53)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 59 70)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 74 71)) trivial ?_ (by omega)
  have hl := Runs.loopV (x := 0) (y := 55) (b := siteRC) (rcInv k (rcStart s)) n
    (fun j => siteCost (Nj (rcStart s) j) (bpj (rcStart s) j))
    (fun j hj x hx => ⟨?_, siteRC_step n k K (rcStart s) pre j hj x hx⟩) (fun x hx => ?_) (rcStart s) ?_
  · refine Runs.seq_pred hl (fun y hy => ?_) (by omega)
    obtain ⟨sT, hT, rfl⟩ := hy
    exact Runs.last (i := .pointerAdd 79 78 43) trivial ⟨sT, hT, rfl⟩ (by omega)
  · obtain ⟨-, -, -, xp, x55, -⟩ := hx
    rw [xp 0 (by simp [RCSp_mem]), pre.p0, x55]; exact_mod_cast not_le.2 hj
  · obtain ⟨-, -, -, xp, x55, -⟩ := hx
    rw [xp 0 (by simp [RCSp_mem]), pre.p0, x55]
  · refine ⟨rfl, rfl, fun q _ => rfl, fun q _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j' hj' => absurd hj' (by omega),
      fun j' hj' => absurd hj' (by omega), fun j' hj' => absurd hj' (by omega), fun z _ _ _ _ => rfl,
      fun j' hj' => absurd hj' (by omega), fun z _ => rfl⟩
    · simp [pre.p55]
    · simp [pre.p57]
    · simp [pre.p58]
    · simp [pre.p59]
    · simp [pre.p74]
    · simp [celj]
    · simp [maxbp, pre.p78]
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
theorem _root_.solution :
    ∀ (n k K : ℕ) (s : MState) (pre : RCPre n k K (rcStart s)),
    Runs RC s (fun y => ∃ sT, rcInv k (rcStart s) n sT ∧ y = ains (.pointerAdd 79 78 43) (tick sT))
      (rcCost (rcStart s) n) :=
  @LindbladStructLearn.Mach.B.RC_run
end LindbladStructLearn.Mach.B
