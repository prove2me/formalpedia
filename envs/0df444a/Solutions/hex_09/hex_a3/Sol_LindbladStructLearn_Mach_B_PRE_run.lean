-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.PRE_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:16.800273+00:00
-- url     : https://prove2.me/submissions/8956d271-dfb1-43dd-8195-82c91b84589d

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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma gtFlag_noLoop (f a b d : ℕ) : (gtFlag f a b d).NoLoop := by simp [gtFlag, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
open Classical in
lemma gtFlag_fin (f a b d : ℕ) (x : MState) (hfd : f ≠ d) :
    let y := (gtFlag f a b d).fin x
    y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧ y.output = x.output ∧ y.durations = x.durations ∧
    y.core.ptrs = Function.update x.core.ptrs f (if x.core.regs b < x.core.regs a then 1 else 0) ∧
    y.core.regs = Function.update x.core.regs d (x.core.regs a - x.core.regs b) ∧
    (gtFlag f a b d).steps x ≤ 4 := by
  intro y
  have hs : (gtFlag f a b d).steps x ≤ 4 :=
    (Stmt2.steps_le_msteps _ _).trans (by simp [gtFlag, sq, Stmt2.msteps])
  by_cases h : x.core.regs a - x.core.regs b ≤ 0
  · have hy : y = ains (.core (.pset f 0)) (tick (ains (.core (.sub d a b)) x)) := by
      simp only [y, gtFlag, sq, Stmt2.fin]; rw [if_pos (by simpa [Function.update_apply, ains_sub, rsu, Stmt2.fin] using h)]; rfl
    rw [hy]
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, hs⟩
    simp only [ains_pset, tick_eq, ains_sub]
    rw [if_neg (by linarith)]
  · have hy : y = tick (ains (.core (.pset f 1)) (tick (ains (.core (.sub d a b)) x))) := by
      simp only [y, gtFlag, sq, Stmt2.fin]; rw [if_neg (by simpa [Function.update_apply, ains_sub, rsu, Stmt2.fin] using h)]; rfl
    rw [hy]
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, hs⟩
    simp only [ains_pset, tick_eq, ains_sub]
    rw [if_pos (by linarith)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
open Classical in
lemma j_loop (x : MState) (X : ℝ) (h61 : x.core.regs 61 = X) (h62 : x.core.regs 62 = 1)
    (h105 : x.core.ptrs 105 = 0) (h10 : x.core.ptrs 10 = 0)
    (h108 : x.core.ptrs 108 = if 1 < X then 1 else 0) :
    Runs (.loop 108 10 jBody) x (fun y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧ y.output = x.output ∧
      y.durations = x.durations ∧ (∀ q, q ≠ 105 → q ≠ 108 → y.core.ptrs q = x.core.ptrs q) ∧
      (∀ q, q ≠ 58 → q ≠ 62 → y.core.regs q = x.core.regs q) ∧ y.core.ptrs 105 = jN X ∧
      y.core.regs 62 = 2 ^ jN X) (jN X * 8 + 1) := by
  set J := jN X
  let Inv : ℕ → MState → Prop := fun i y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧
    y.output = x.output ∧ y.durations = x.durations ∧ (∀ q, q ≠ 105 → q ≠ 108 → y.core.ptrs q = x.core.ptrs q) ∧
    (∀ q, q ≠ 58 → q ≠ 62 → y.core.regs q = x.core.regs q) ∧ y.core.ptrs 105 = i ∧
    y.core.regs 62 = 2 ^ i ∧ y.core.ptrs 108 = if (2 : ℝ) ^ i < X then 1 else 0
  refine (Runs.loop (x := 108) (y := 10) Inv J 6 (fun i hi y hy => ⟨?_, ?_⟩) (fun y hy => ?_) x
    ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, by simp [h105], by simp [h62],
      by simp [h108]⟩).mono (fun z ⟨sT, hT, e⟩ => by
        subst e; exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
          hT.2.2.2.2.2.2.2.1⟩) (le_of_eq (by ring))
  · obtain ⟨-, -, -, -, yp, -, -, -, y108⟩ := hy
    have : (2 : ℝ) ^ i < X := by
      have := Nat.find_min (j_exists X) hi; push Not at this; exact this
    rw [y108, if_pos this, yp 10 (by decide) (by decide), h10]; norm_num
  · obtain ⟨yi, ym, yo, yd, yp, yr, y105, y62, y108⟩ := hy
    refine Runs.of_fin (by simp [jBody, sq, Stmt2.NoLoop, Plain, gtFlag_noLoop]) ?_
      ((Stmt2.steps_le_msteps _ _).trans (by simp [jBody, gtFlag, sq, Stmt2.msteps]))
    set z := ains (.core (.pinc 105)) (ains (.core (.add 62 62 62)) (tick y)) with hz
    have e : jBody.fin (tick y) = (gtFlag 108 61 62 58).fin z := rfl
    rw [e]
    obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := gtFlag_fin 108 61 62 58 z (by decide)
    simp only [tick_eq]
    have z62 : z.core.regs 62 = 2 ^ (i + 1) := by simp [hz, Function.update_apply, y62]; ring
    have z61 : z.core.regs 61 = X := by simp [hz, Function.update_apply, yr 61 (by decide) (by decide), h61]
    refine ⟨g1.trans yi, g2.trans ym, g3.trans yo, g4.trans yd, fun q a1 a2 => ?_, fun q a1 a2 => ?_, ?_, ?_, ?_⟩
    · rw [g5, Function.update_apply, if_neg a2]; simp [hz, Function.update_apply, a1, yp q a1 a2]
    · rw [g6, Function.update_apply, if_neg a1]; simp [hz, Function.update_apply, a2, yr q a1 a2]
    · rw [g5, Function.update_apply, if_neg (by decide)]; simp [hz, y105]
    · rw [g6, Function.update_apply, if_neg (by decide), z62]
    · rw [g5, Function.update_apply, if_pos rfl, z62, z61]
  · obtain ⟨-, -, -, -, yp, -, -, -, y108⟩ := hy
    have : ¬ (2 : ℝ) ^ J < X := by have := Nat.find_spec (j_exists X); push Not; exact this
    rw [y108, if_neg this, yp 10 (by decide) (by decide), h10]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
open Classical in
lemma ceil_loop (x : MState) (rl : ℝ) (hrl : 0 ≤ rl) (h67 : x.core.regs 67 = rl) (h70 : x.core.regs 70 = 0)
    (h107 : x.core.ptrs 107 = 0) (h10 : x.core.ptrs 10 = 0)
    (h109 : x.core.ptrs 109 = if 0 < rl then 1 else 0) :
    Runs (.loop 109 10 ceilBody) x (fun y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧ y.output = x.output ∧
      y.durations = x.durations ∧ (∀ q, q ≠ 107 → q ≠ 109 → y.core.ptrs q = x.core.ptrs q) ∧
      (∀ q, q ≠ 58 → q ≠ 70 → y.core.regs q = x.core.regs q) ∧ y.core.ptrs 107 = ⌈rl⌉₊ ∧
      y.core.regs 70 = ⌈rl⌉₊) (⌈rl⌉₊ * 8 + 1) := by
  set C := ⌈rl⌉₊
  let Inv : ℕ → MState → Prop := fun i y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧
    y.output = x.output ∧ y.durations = x.durations ∧ (∀ q, q ≠ 107 → q ≠ 109 → y.core.ptrs q = x.core.ptrs q) ∧
    (∀ q, q ≠ 58 → q ≠ 70 → y.core.regs q = x.core.regs q) ∧ y.core.ptrs 107 = i ∧
    y.core.regs 70 = i ∧ y.core.ptrs 109 = if (i : ℝ) < rl then 1 else 0
  refine (Runs.loop (x := 109) (y := 10) Inv C 6 (fun i hi y hy => ⟨?_, ?_⟩) (fun y hy => ?_) x
    ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, by simp [h107], by simp [h70],
      by simp [h109]⟩).mono (fun z ⟨sT, hT, e⟩ => by
        subst e; exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
          hT.2.2.2.2.2.2.2.1⟩) (le_of_eq (by ring))
  · obtain ⟨-, -, -, -, yp, -, -, -, y109⟩ := hy
    have : (i : ℝ) < rl := Nat.lt_ceil.1 hi
    rw [y109, if_pos this, yp 10 (by decide) (by decide), h10]; norm_num
  · obtain ⟨yi, ym, yo, yd, yp, yr, y107, y70, y109⟩ := hy
    refine Runs.of_fin (by simp [ceilBody, sq, Stmt2.NoLoop, Plain, gtFlag_noLoop]) ?_
      ((Stmt2.steps_le_msteps _ _).trans (by simp [ceilBody, gtFlag, sq, Stmt2.msteps]))
    set z := ains (.pointerReal 70 107) (ains (.core (.pinc 107)) (tick y)) with hz
    have e : ceilBody.fin (tick y) = (gtFlag 109 67 70 58).fin z := rfl
    rw [e]
    obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := gtFlag_fin 109 67 70 58 z (by decide)
    simp only [tick_eq]
    have z70 : z.core.regs 70 = ((i + 1 : ℕ) : ℝ) := by simp [hz, Function.update_apply, y107]
    have z67 : z.core.regs 67 = rl := by simp [hz, Function.update_apply, yr 67 (by decide) (by decide), h67]
    refine ⟨g1.trans yi, g2.trans ym, g3.trans yo, g4.trans yd, fun q a1 a2 => ?_, fun q a1 a2 => ?_, ?_, ?_, ?_⟩
    · rw [g5, Function.update_apply, if_neg a2]; simp [hz, Function.update_apply, a1, yp q a1 a2]
    · rw [g6, Function.update_apply, if_neg a1]; simp [hz, Function.update_apply, a2, yr q a1 a2]
    · rw [g5, Function.update_apply, if_neg (by decide)]; simp [hz, y107]
    · rw [g6, Function.update_apply, if_neg (by decide), z70]
    · rw [g5, Function.update_apply, if_pos rfl, z70, z67]
  · obtain ⟨-, -, -, -, yp, -, -, -, y109⟩ := hy
    have : ¬ (C : ℝ) < rl := not_lt.2 (Nat.le_ceil rl)
    rw [y109, if_neg this, yp 10 (by decide) (by decide), h10]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma preA1_fin (k : ℕ) (x : MState) (h10 : x.core.ptrs 10 = 0) :
    let u := (preA1 k).fin x
    u.intMem = x.intMem ∧ u.core.mem = x.core.mem ∧ u.output = x.output ∧ u.durations = x.durations ∧
    (∀ q, q ≠ 0 → q ≠ 100 → q ≠ 111 → q ≠ 112 → q ≠ 113 → u.core.ptrs q = x.core.ptrs q) ∧
    (∀ q, q < 50 ∨ 63 < q → u.core.regs q = x.core.regs q) ∧
    u.core.ptrs 0 = x.intMem 0 ∧ u.core.ptrs 112 = 0 ∧ u.core.ptrs 113 = k ∧
    u.core.regs 50 = x.core.mem 1 ∧ u.core.regs 52 = x.core.mem 3 ∧
    u.core.regs 53 = x.core.mem 1 * x.core.mem 2 ∧ u.core.regs 59 = k + 1 ∧
    u.core.regs 60 = (x.intMem 0 : ℝ) ∧ u.core.regs 61 = 16 ∧ u.core.regs 63 = 1 ∧ (preA1 k).steps x = 15 := by
  intro u
  simp [u, preA1, sq, Stmt2.fin, Stmt2.steps, Function.update_apply, h10]
  exact ⟨fun q h1 h2 h3 h4 h5 => by simp [h1, h2, h3, h4, h5], fun q hq => by split_ifs <;> first | rfl | omega⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma k_loop (k : ℕ) (x : MState) (h113 : x.core.ptrs 113 = k) (h112 : x.core.ptrs 112 = 0)
    (a b : ℝ) (h59 : x.core.regs 59 = a) (h60 : x.core.regs 60 = b) (h61 : x.core.regs 61 = 16)
    (h63 : x.core.regs 63 = 1) :
    Runs (.loop 113 112 kBodyP) x (fun y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧ y.output = x.output ∧
      y.durations = x.durations ∧ (∀ q, q ≠ 112 → y.core.ptrs q = x.core.ptrs q) ∧
      (∀ q, q ≠ 59 → q ≠ 63 → y.core.regs q = x.core.regs q) ∧
      y.core.regs 59 = a * (b * 16) ^ k ∧ y.core.regs 63 = 16 ^ k) (k * (4 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun j y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧
    y.output = x.output ∧ y.durations = x.durations ∧ (∀ q, q ≠ 112 → y.core.ptrs q = x.core.ptrs q) ∧
    y.core.ptrs 112 = j ∧ (∀ q, q ≠ 59 → q ≠ 63 → y.core.regs q = x.core.regs q) ∧
    y.core.regs 59 = a * (b * 16) ^ j ∧ y.core.regs 63 = 16 ^ j
  refine (Runs.forLoop (x := 113) (y := 112) Inv k 4 (fun j y hy => ⟨?_, hy.2.2.2.2.2.1⟩) (fun j hj y hy => ?_) x
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by simp [h112], fun _ _ _ => rfl, by simp [h59], by simp [h63]⟩).mono
    (fun z ⟨sT, hT, e⟩ => by
      subst e
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1,
        hT.2.2.2.2.2.2.2.2⟩) le_rfl
  · rw [hy.2.2.2.2.1 113 (by decide), h113]
  · obtain ⟨yi, ym, yo, yd, yp, y112, yr, y59, y63⟩ := hy
    refine Runs.of_fin (by simp [kBodyP, sq, Stmt2.NoLoop, Plain]) ?_ (by simp [kBodyP, sq, Stmt2.steps])
    have r60 : y.core.regs 60 = b := by rw [yr 60 (by decide) (by decide), h60]
    have r61 : y.core.regs 61 = 16 := by rw [yr 61 (by decide) (by decide), h61]
    simp only [kBodyP, sq, Stmt2.fin, rmu, pin, ains_mul, ains_pinc, tick_eq]
    refine ⟨yi, ym, yo, yd, fun q hq => ?_, ?_, fun q h1 h2 => ?_, ?_, ?_⟩
    · simp [Function.update_apply, hq, yp q hq]
    · simp [y112]
    · simp [Function.update_apply, h1, h2, yr q h1 h2]
    · simp [Function.update_apply, y59, r60, r61]; ring
    · simp [Function.update_apply, y63, r61]; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 4000000 in
lemma preA2_fin (x : MState) :
    let u := preA2.fin x
    u.intMem = x.intMem ∧ u.core.mem = x.core.mem ∧ u.output = x.output ∧ u.durations = x.durations ∧
    (∀ q, q ≠ 105 → q ≠ 108 → u.core.ptrs q = x.core.ptrs q) ∧
    (∀ q, q ≠ 57 → q ≠ 58 → q ≠ 61 → q ≠ 62 → u.core.regs q = x.core.regs q) ∧
    u.core.ptrs 105 = 0 ∧ u.core.regs 62 = 1 ∧
    u.core.regs 61 = x.core.regs 59 * 8 / x.core.regs 52 ∧
    u.core.ptrs 108 = (if 1 < x.core.regs 59 * 8 / x.core.regs 52 then 1 else 0) ∧ preA2.steps x ≤ 9 := by
  intro u
  set z := ains (.core (.pset 105 0)) (ains (.core (.const 62 1)) (ains (.core (.div 61 61 52))
    (ains (.core (.mul 61 59 57)) (ains (.core (.const 57 8)) x)))) with hz
  have e : u = (gtFlag 108 61 62 58).fin z := rfl
  have es : preA2.steps x = 5 + (gtFlag 108 61 62 58).steps z := by
    simp only [preA2, sq, Stmt2.steps, rcn, rmu, rdi, ps, Stmt2.fin, hz]; omega
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := gtFlag_fin 108 61 62 58 z (by decide)
  rw [← e] at g1 g2 g3 g4 g5 g6
  have z61 : z.core.regs 61 = x.core.regs 59 * 8 / x.core.regs 52 := by simp [hz, Function.update_apply]
  have z62 : z.core.regs 62 = 1 := by simp [hz, Function.update_apply]
  refine ⟨by rw [g1]; simp [hz], by rw [g2]; simp [hz], by rw [g3]; simp [hz], by rw [g4]; simp [hz],
    fun q h1 h2 => ?_, fun q h1 h2 h3 h4 => ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [g5]; simp [hz, Function.update_apply, h1, h2]
  · rw [g6]; simp [hz, Function.update_apply, h1, h2, h3, h4]
  · rw [g5]; simp [hz, Function.update_apply]
  · rw [g6]; simp [Function.update_apply, z62]
  · rw [g6]; simp [Function.update_apply, z61]
  · rw [g5]; simp [Function.update_apply, z61, z62]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 4000000 in
lemma preA3_fin (x : MState) :
    let u := preA3.fin x
    u.intMem = x.intMem ∧ u.core.mem = x.core.mem ∧ u.output = x.output ∧ u.durations = x.durations ∧
    (∀ q, q ≠ 107 → q ≠ 109 → u.core.ptrs q = x.core.ptrs q) ∧
    (∀ q, q < 58 ∨ 70 < q → u.core.regs q = x.core.regs q) ∧
    u.core.ptrs 107 = 0 ∧ u.core.regs 70 = 0 ∧
    u.core.regs 67 = (x.core.ptrs 105 : ℝ) * 4096 * x.core.regs 63 / (x.core.regs 53 * x.core.regs 53) ∧
    u.core.ptrs 109 = (if 0 < (x.core.ptrs 105 : ℝ) * 4096 * x.core.regs 63 / (x.core.regs 53 * x.core.regs 53)
      then 1 else 0) ∧ preA3.steps x ≤ 12 := by
  intro u
  set z := ains (.core (.pset 107 0)) (ains (.core (.const 70 0)) (ains (.core (.div 67 67 66))
    (ains (.core (.mul 66 53 53)) (ains (.core (.mul 67 67 63)) (ains (.core (.mul 67 64 65))
    (ains (.core (.const 65 4096)) (ains (.pointerReal 64 105) x))))))) with hz
  have e : u = (gtFlag 109 67 70 58).fin z := rfl
  have es : preA3.steps x = 8 + (gtFlag 109 67 70 58).steps z := by
    simp only [preA3, sq, Stmt2.steps, rcn, rmu, rdi, ps, p2r, Stmt2.fin, hz]; omega
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := gtFlag_fin 109 67 70 58 z (by decide)
  rw [← e] at g1 g2 g3 g4 g5 g6
  have z67 : z.core.regs 67 = (x.core.ptrs 105 : ℝ) * 4096 * x.core.regs 63 / (x.core.regs 53 * x.core.regs 53) := by
    simp [hz, Function.update_apply]
  have z70 : z.core.regs 70 = 0 := by simp [hz, Function.update_apply]
  refine ⟨by rw [g1]; simp [hz], by rw [g2]; simp [hz], by rw [g3]; simp [hz], by rw [g4]; simp [hz],
    fun q h1 h2 => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [g5]; simp [hz, Function.update_apply, h1, h2]
  · rw [g6]; simp only [hz, Function.update_apply, ains_pset, ains_const, ains_div, ains_mul, ains_p2r]
    split_ifs <;> first | rfl | omega
  · rw [g5]; simp [hz, Function.update_apply]
  · rw [g6]; simp [Function.update_apply, z70]
  · rw [g6]; simp [Function.update_apply, z67]
  · rw [g5]; simp [Function.update_apply, z67, z70]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma preA4_fin (x : MState) :
    let u := preA4.fin x
    u.core.mem = x.core.mem ∧ u.output = x.output ∧ u.durations = x.durations ∧
    u.intMem = Function.update x.intMem 1 (x.core.ptrs 107) ∧
    (∀ q, q ≠ 100 → q ≠ 250 → u.core.ptrs q = x.core.ptrs q) ∧ u.core.ptrs 250 = x.intMem 1 ∧
    (∀ q, q ≠ 0 → u.core.regs q = x.core.regs q) ∧ u.core.regs 0 = x.core.mem 1 ∧ preA4.steps x = 4 := by
  intro u
  simp [u, preA4, sq, Stmt2.fin, Stmt2.steps, Function.update_apply]
  exact ⟨fun q h1 h2 => by simp [h1, h2], fun q hq => by simp [hq]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 8000000 in
lemma S0x_fin (k n M : ℕ) (x : MState) (h10 : x.core.ptrs 10 = 0)
    (hx : x.intMem = fun z => if z = 0 then (n : ℤ) else if z = 1 then (M : ℤ) else 0) :
    let u := (S0x k).fin x
    u.output = x.output ∧ u.durations = x.durations ∧ u.core.mem = x.core.mem ∧
    u.core.ptrs 0 = n ∧ u.core.ptrs 1 = M ∧ u.core.ptrs 2 = 4 * n ∧ u.core.ptrs 3 = 0 ∧
    u.core.ptrs 4 = A1.cSAMP k ∧ u.core.ptrs 10 = 0 ∧ u.core.ptrs 11 = 1 ∧
    u.core.ptrs 18 = 3 * k + 3 ∧ u.core.ptrs 43 = 3 ∧ u.core.ptrs 45 = 2 ∧ u.core.ptrs 46 = k ∧
    u.core.ptrs 47 = 4 ∧ u.core.ptrs 250 = x.core.ptrs 250 ∧
    u.core.regs 0 = x.core.regs 0 ∧ u.core.regs 4 = 4 ∧ u.core.regs 5 = 1 ∧ u.core.regs 6 = 1 / M ∧
    u.intMem = A1.mem0 n M ∧ (S0x k).steps x = 71 := by
  intro u
  simp only [u, S0x, A1.tableEntries, List.map, List.cons_append, List.nil_append, sq, Stmt2.fin, Stmt2.steps,
    ild, ps, pad, ist, rcn, p2r, rdi, ains_iload, ains_pset, ains_padd, ains_istore, ains_const, ains_p2r, ains_div]
  simp [Function.update_apply, h10, hx]
  refine ⟨by ring, ?_⟩
  funext z; simp only [Function.update_apply, A1.mem0]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma preA1_noLoop (k : ℕ) : (preA1 k).NoLoop := by simp [preA1, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma preA2_noLoop : preA2.NoLoop := by simp [preA2, sq, Stmt2.NoLoop, Plain, gtFlag_noLoop]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma preA3_noLoop : preA3.NoLoop := by simp [preA3, sq, Stmt2.NoLoop, Plain, gtFlag_noLoop]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma preA4_noLoop : preA4.NoLoop := by simp [preA4, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma S0x_noLoop (k : ℕ) : (S0x k).NoLoop := by
  simp [S0x, A1.tableEntries, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 16000000 in
theorem preA_run (k n T : ℕ) (t η δ : ℝ) (htη : 0 < t * η) (hδ : 0 < δ) (x : MState) (h10 : x.core.ptrs 10 = 0)
    (hx : x.intMem = fun z => if z = 0 then (n : ℤ) else if z = 1 then (T : ℤ) else 0)
    (m1 : x.core.mem 1 = t) (m2 : x.core.mem 2 = η) (m3 : x.core.mem 3 = δ) :
    Runs (preA k) x (fun y => y.output = x.output ∧ y.durations = x.durations ∧ y.core.mem = x.core.mem ∧
      y.core.ptrs 10 = 0 ∧ y.core.ptrs 250 = T ∧ y.core.regs 0 = t ∧
      y.intMem = fun z => if z = 0 then (n : ℤ) else if z = 1 then (Mval k n t η δ : ℤ) else 0)
      (15 + (k * (4 + 2) + 1) + 9 + (jN (X1 k n δ) * 8 + 1) + 12 + (Mval k n t η δ * 8 + 1) + 4) := by
  have hn0 : x.intMem 0 = n := by rw [hx]; simp
  have hT1 : x.intMem 1 = T := by rw [hx]; simp
  unfold preA
  simp only [sq]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := preA1_fin k x h10
  refine Runs.seq_le (Runs.fin (preA1_noLoop k) x) (fun y1 e1 => ?_) (c2 := (k * (4 + 2) + 1) + 9 +
    (jN (X1 k n δ) * 8 + 1) + 12 + (Mval k n t η δ * 8 + 1) + 4) (by rw [a17]; omega)
  subst e1
  set y1 := (preA1 k).fin x
  -- K loop
  refine Runs.seq_le (k_loop k y1 a9 a8 _ _ a13 a14 a15 a16) (fun y2 hy2 => ?_)
    (c2 := 9 + (jN (X1 k n δ) * 8 + 1) + 12 + (Mval k n t η δ * 8 + 1) + 4) (by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hy2
  -- preA2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := preA2_fin y2
  refine Runs.seq_le (Runs.fin preA2_noLoop y2) (fun y3 e3 => ?_)
    (c2 := (jN (X1 k n δ) * 8 + 1) + 12 + (Mval k n t η δ * 8 + 1) + 4) (by omega)
  subst e3
  set y3 := preA2.fin y2
  have hX : y3.core.regs 61 = X1 k n δ := by
    rw [c9, b7, b6 52 (by decide) (by decide), a11, m3, hn0]; unfold X1; push_cast; ring
  have h10' : y2.core.ptrs 10 = 0 := by rw [b5 10 (by decide), a5 10 (by decide) (by decide) (by decide) (by decide) (by decide), h10]
  -- J loop
  refine Runs.seq_le (j_loop y3 (X1 k n δ) hX c8 c7 (by rw [c5 10 (by decide) (by decide), h10'])
    (by rw [c10, ← hX, c9])) (fun y4 hy4 => ?_)
    (c2 := 12 + (Mval k n t η δ * 8 + 1) + 4) (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hy4
  -- preA3
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := preA3_fin y4
  refine Runs.seq_le (Runs.fin preA3_noLoop y4) (fun y5 e5' => ?_)
    (c2 := (Mval k n t η δ * 8 + 1) + 4) (by omega)
  subst e5'
  set y5 := preA3.fin y4
  have h53 : y4.core.regs 53 = t * η := by
    rw [d6 53 (by decide) (by decide), c6 53 (by decide) (by decide) (by decide) (by decide),
      b6 53 (by decide) (by decide), a12, m1, m2]
  have h63 : y4.core.regs 63 = 16 ^ k := by
    rw [d6 63 (by decide) (by decide), c6 63 (by decide) (by decide) (by decide) (by decide), b8]
  have hrl : y5.core.regs 67 = (jN (X1 k n δ) : ℝ) * 4096 * 16 ^ k / ((t * η) * (t * η)) := by
    rw [e9, d7, h53, h63]; push_cast; ring
  have hrl0 : 0 ≤ (jN (X1 k n δ) : ℝ) * 4096 * 16 ^ k / ((t * η) * (t * η)) := by positivity
  have h10'' : y5.core.ptrs 10 = 0 := by
    rw [e5 10 (by decide) (by decide), d5 10 (by decide) (by decide), c5 10 (by decide) (by decide), h10']
  -- ceil loop
  refine Runs.seq_le (ceil_loop y5 _ hrl0 hrl e8 e7 h10'' (by rw [e10, ← hrl, e9])) (fun y6 hy6 => ?_)
    (c2 := 4) (by unfold Mval; omega)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hy6
  -- preA4
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := preA4_fin y6
  refine Runs.of_fin preA4_noLoop ?_ (by rw [g9])
  have hint6 : y6.intMem = x.intMem := by rw [f1, e1, d1, c1, b1, a1]
  have hmem6 : y6.core.mem = x.core.mem := by rw [f2, e2, d2, c2, b2, a2]
  refine ⟨by rw [g2, f3, e3, d3, c3, b3, a3], by rw [g3, f4, e4, d4, c4, b4, a4], by rw [g1, hmem6], ?_, ?_, ?_, ?_⟩
  · rw [g5 10 (by decide) (by decide), f5 10 (by decide) (by decide), h10'']
  · rw [g6, hint6, hT1]
  · rw [g8, hmem6, m1]
  · rw [g4, hint6, f7, hx]; unfold Mval; funext z
    simp only [Function.update_apply]
    split_ifs <;> simp_all
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
theorem PRE_run (k n T : ℕ) (t η δ : ℝ) (htη : 0 < t * η) (hδ : 0 < δ) (x : MState) (h10 : x.core.ptrs 10 = 0)
    (hx : x.intMem = fun z => if z = 0 then (n : ℤ) else if z = 1 then (T : ℤ) else 0)
    (m1 : x.core.mem 1 = t) (m2 : x.core.mem 2 = η) (m3 : x.core.mem 3 = δ) :
    Runs (PRE k) x (PreOut k n (Mval k n t η δ) T t x) (preCost k n t η δ) := by
  unfold PRE
  refine Runs.seq_le (preA_run k n T t η δ htη hδ x h10 hx m1 m2 m3) (fun y hy => ?_) (c2 := 71)
    (by unfold preCost; omega)
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := hy
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22⟩ :=
    S0x_fin k n (Mval k n t η δ) y y4 y7
  refine Runs.of_fin (S0x_noLoop k) ?_ (by rw [s22])
  exact ⟨by rw [s1, y1], by rw [s2, y2], by rw [s3, y3], s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
    by rw [s16, y5], by rw [s17, y6], s18, s19, s20, s21⟩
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
theorem _root_.solution :
    ∀ (k n T : ℕ) (t η δ : ℝ) (htη : 0 < t * η) (hδ : 0 < δ) (x : MState) (h10 : x.core.ptrs 10 = 0)
    (hx : x.intMem = fun z => if z = 0 then (n : ℤ) else if z = 1 then (T : ℤ) else 0)
    (m1 : x.core.mem 1 = t) (m2 : x.core.mem 2 = η) (m3 : x.core.mem 3 = δ),
    Runs (PRE k) x (PreOut k n (Mval k n t η δ) T t x) (preCost k n t η δ) :=
  @LindbladStructLearn.Mach.B.PRE_run
end LindbladStructLearn.Mach.B
