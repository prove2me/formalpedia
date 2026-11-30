-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.RD3_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:15:00.867806+00:00
-- url     : https://prove2.me/submissions/dc04899d-5a80-4b86-91bf-9a54862df0ed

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
lemma tick_ptrs (s : MState) : (tick s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_regs (s : MState) : (tick s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_mem (s : MState) : (tick s).core.mem = s.core.mem := rfl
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
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
/-- the number loop writes prefixes of `L` bits -/
lemma num_loop (L : ℕ) (x : MState) (hL : x.core.ptrs 140 = L) (h10 : x.core.ptrs 10 = 0)
    (h142 : x.core.ptrs 142 = 0) (h143 : x.core.ptrs 143 = 1) (h144 : x.core.ptrs 144 = 0)
    (hdis : ∀ i j : ℕ, i < L → j < L → x.core.ptrs 141 + j ≠ x.core.ptrs 132 + i) :
    Runs (.loop 140 144 numBody) x (fun y => y.core.mem = x.core.mem ∧ y.core.regs = x.core.regs ∧
      y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q ≠ 132 → q ≠ 141 → q ≠ 142 → q ≠ 143 → q ≠ 144 → q ≠ 145 → y.core.ptrs q = x.core.ptrs q) ∧
      y.core.ptrs 132 = x.core.ptrs 132 + L ∧ y.core.ptrs 141 = x.core.ptrs 141 + L ∧
      y.core.ptrs 142 = pref x.intMem (x.core.ptrs 132) L ∧
      (∀ j, 1 ≤ j → j ≤ L → y.intMem (x.core.ptrs 141 + j - 1) = pref x.intMem (x.core.ptrs 132) j) ∧
      (∀ z, (∀ j, 1 ≤ j → j ≤ L → z ≠ x.core.ptrs 141 + j - 1) → y.intMem z = x.intMem z)) (L * 12 + 1) := by
  let Inv : ℕ → MState → Prop := fun i y => y.core.mem = x.core.mem ∧ y.core.regs = x.core.regs ∧
      y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q ≠ 132 → q ≠ 141 → q ≠ 142 → q ≠ 143 → q ≠ 144 → q ≠ 145 → y.core.ptrs q = x.core.ptrs q) ∧
      y.core.ptrs 132 = x.core.ptrs 132 + i ∧ y.core.ptrs 141 = x.core.ptrs 141 + i ∧
      y.core.ptrs 142 = pref x.intMem (x.core.ptrs 132) i ∧ y.core.ptrs 143 = 2 ^ i ∧ y.core.ptrs 144 = i ∧
      (∀ j, 1 ≤ j → j ≤ i → y.intMem (x.core.ptrs 141 + j - 1) = pref x.intMem (x.core.ptrs 132) j) ∧
      (∀ z, (∀ j, 1 ≤ j → j ≤ i → z ≠ x.core.ptrs 141 + j - 1) → y.intMem z = x.intMem z)
  refine (Runs.forLoop (x := 140) (y := 144) Inv L 10
    (fun i y hy => ⟨by rw [hy.2.2.2.2.1 140 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hL], hy.2.2.2.2.2.2.2.2.2.1⟩)
    (fun i hi y hy => ?_) x ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ => rfl, by simp, by simp, by simp [h142, pref],
      by simp [h143], by simp [h144], fun j h1 h2 => absurd h2 (by omega), fun _ _ => rfl⟩).mono
    (fun w ⟨sT, hT, e⟩ => by
      subst e
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
        hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2.2⟩) (le_of_eq (by ring))
  obtain ⟨ym, yr, yo, yd, yp, y132, y141, y142, y143, y144, yW, yZ⟩ := hy
  have rb : y.intMem (x.core.ptrs 132 + i) = x.intMem (x.core.ptrs 132 + i) :=
    yZ _ (fun j h1 h2 => (hdis i (j - 1) hi (by omega)).symm ∘ (fun h => by rw [h]; congr 1; omega))
  have p10 : y.core.ptrs 10 = 0 := by rw [yp 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), h10]
  set y1 := ains (.integerLoad 145 132) (tick y) with hy1
  have y1_145 : y1.core.ptrs 145 = x.intMem (x.core.ptrs 132 + i) := by simp [hy1, y132, rb]
  refine Runs.of_fin (by simp [numBody, sq, Stmt2.NoLoop, Plain]) ?_
    ((Stmt2.steps_le_msteps _ _).trans (by simp [numBody, sq, Stmt2.msteps]))
  have key : ∀ v : ℤ, v = (if 0 < x.intMem (x.core.ptrs 132 + ↑i) then 2 ^ i else 0) →
      ∀ z : MState, z.core.ptrs = Function.update y1.core.ptrs 142 (y1.core.ptrs 142 + v) →
      z.intMem = y1.intMem → z.core.mem = y1.core.mem → z.core.regs = y1.core.regs → z.output = y1.output →
      z.durations = y1.durations →
      Inv (i + 1) (tick (ains (.core (.pinc 144)) (ains (.core (.pinc 141)) (ains (.integerStore 141 142)
        (ains (.core (.pinc 132)) (ains (.pointerAdd 143 143 143) z)))))) := by
    intro v hv z zp zi zm zr zo zd
    simp only [ains_pinc, ains_istore, ains_padd, tick_eq]
    refine ⟨zm.trans ym, zr.trans yr, zo.trans yo, zd.trans yd, fun q a1 a2 a3 a4 a5 a6 => ?_, ?_, ?_, ?_, ?_,
      ?_, fun j h1 h2 => ?_, fun w hw => ?_⟩
    · simp [Function.update_apply, a1, a2, a3, a4, a5, zp, hy1, a6, yp q a1 a2 a3 a4 a5 a6]
    · simp [Function.update_apply, zp, hy1, y132]; ring
    · simp [Function.update_apply, zp, hy1, y141]; ring
    · simp [Function.update_apply, zp, hy1, y142, pref, hv]
    · simp [Function.update_apply, zp, hy1, y143]; ring
    · simp [Function.update_apply, zp, hy1, y144]
    · rw [Function.update_apply, zi]
      simp only [zp, hy1, ains_iload, tick_eq, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, y141]
      rcases Nat.lt_or_eq_of_le h2 with h | h
      · rw [if_neg (by omega)]; exact yW j h1 (by omega)
      · subst h; rw [if_pos (by push_cast; ring)]; simp [y142, pref, hv]
    · rw [Function.update_apply, zi]
      simp only [zp, hy1, ains_iload, tick_eq, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, y141]
      rw [if_neg (by have := hw (i + 1) (by omega) le_rfl; push_cast at this ⊢; intro h; apply this; rw [h]; ring)]
      exact yZ w (fun j h1 h2 => hw j h1 (by omega))
  by_cases hb : 0 < x.intMem (x.core.ptrs 132 + ↑i)
  · have c : ¬ y1.core.ptrs 145 ≤ y1.core.ptrs 10 := by
      rw [y1_145]; simp [hy1, p10]; exact hb
    have e : numBody.fin (tick y) = ains (.core (.pinc 144)) (ains (.core (.pinc 141)) (ains (.integerStore 141 142)
        (ains (.core (.pinc 132)) (ains (.pointerAdd 143 143 143) (tick (ains (.pointerAdd 142 142 143)
        (tick y1))))))) := by
      simp only [numBody, sq, Stmt2.fin]
      rw [show (ild 145 132).fin (tick y) = y1 from rfl, if_neg c]; rfl
    rw [e]
    refine key _ (by rw [if_pos hb]) _ ?_ rfl rfl rfl rfl rfl
    simp [hy1, y143, Function.update_apply]
  · have c : y1.core.ptrs 145 ≤ y1.core.ptrs 10 := by
      rw [y1_145]; simp [hy1, p10]; exact not_lt.1 hb
    have e : numBody.fin (tick y) = ains (.core (.pinc 144)) (ains (.core (.pinc 141)) (ains (.integerStore 141 142)
        (ains (.core (.pinc 132)) (ains (.pointerAdd 143 143 143) (ains (.core (.pcopy 0 0)) (tick y1)))))) := by
      simp only [numBody, sq, Stmt2.fin]
      rw [show (ild 145 132).fin (tick y) = y1 from rfl, if_pos c]; rfl
    rw [e]
    refine key _ (by rw [if_neg hb]) _ ?_ rfl rfl rfl rfl rfl
    funext q; simp [Function.update_apply]
    intro h; subst h; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
/-- `numLoop` writes the `L+1` prefix values at `w..w+L` -/
lemma numLoop_run (L : ℕ) (x : MState) (hL : x.core.ptrs 140 = L) (h10 : x.core.ptrs 10 = 0)
    (hdis : ∀ i j : ℕ, i < L → j ≤ L → x.core.ptrs 141 + j ≠ x.core.ptrs 132 + i) :
    Runs numLoop x (fun y => y.core.mem = x.core.mem ∧ y.core.regs = x.core.regs ∧
      y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q ≠ 132 → q ≠ 141 → q ≠ 142 → q ≠ 143 → q ≠ 144 → q ≠ 145 → y.core.ptrs q = x.core.ptrs q) ∧
      y.core.ptrs 132 = x.core.ptrs 132 + L ∧ y.core.ptrs 141 = x.core.ptrs 141 + L + 1 ∧
      y.core.ptrs 142 = pref x.intMem (x.core.ptrs 132) L ∧
      (∀ j, j ≤ L → y.intMem (x.core.ptrs 141 + j) = pref x.intMem (x.core.ptrs 132) j) ∧
      (∀ z, (∀ j, j ≤ L → z ≠ x.core.ptrs 141 + j) → y.intMem z = x.intMem z)) (L * 12 + 6) := by
  have hstr : numLoop = .seq (ps 142 0) (.seq (ps 143 1) (.seq (ist 141 142) (.seq (pin 141) (.seq (ps 144 0)
      (.loop 140 144 numBody))))) := rfl
  rw [hstr]
  refine Runs.ins_pred (i := .core (.pset 142 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 143 1)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .integerStore 141 142) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 141)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 144 0)) trivial ?_ (by omega)
  set x5 := ains (.core (.pset 144 0)) (ains (.core (.pinc 141)) (ains (.integerStore 141 142)
    (ains (.core (.pset 143 1)) (ains (.core (.pset 142 0)) x)))) with hx5
  have x5i : x5.intMem = Function.update x.intMem (x.core.ptrs 141) 0 := by simp [hx5, Function.update_apply]
  have x5_141 : x5.core.ptrs 141 = x.core.ptrs 141 + 1 := by simp [hx5, Function.update_apply]
  have x5_132 : x5.core.ptrs 132 = x.core.ptrs 132 := by simp [hx5, Function.update_apply]
  have hb : ∀ i : ℕ, i < L → x5.intMem (x.core.ptrs 132 + i) = x.intMem (x.core.ptrs 132 + i) := by
    intro i hi; rw [x5i, Function.update_apply, if_neg (fun h => hdis i 0 hi (Nat.zero_le _) (by rw [← h]; ring))]
  have hpref : ∀ j, j ≤ L → pref x5.intMem (x.core.ptrs 132) j = pref x.intMem (x.core.ptrs 132) j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => simp only [pref]; rw [ih (by omega), hb j (by omega)]
  have hn := num_loop L x5 (by simp [hx5, Function.update_apply, hL]) (by simp [hx5, Function.update_apply, h10])
    (by simp [hx5]) (by simp [hx5]) (by simp [hx5])
    (fun i j hi hj => by
      rw [x5_141, x5_132]; have := hdis i (j + 1) hi (by omega); push_cast at this; rwa [add_assoc, add_comm 1])
  refine hn.mono (fun y hy => ?_) (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hy
  refine ⟨a1.trans (by simp [hx5]), a2.trans (by simp [hx5]), a3.trans (by simp [hx5]), a4.trans (by simp [hx5]),
    fun q q1 q2 q3 q4 q5 q6 => ?_, ?_, ?_, ?_, fun j hj => ?_, fun z hz => ?_⟩
  · rw [a5 q q1 q2 q3 q4 q5 q6]; simp [hx5, Function.update_apply, q2, q3, q4, q5]
  · rw [a6, x5_132]
  · rw [a7, x5_141]; ring
  · rw [a8, x5_132, hpref L le_rfl]
  · rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      rw [a10 _ (fun j' h1 h2 => by rw [x5_141]; omega), x5i]; simp [pref]
    · have := a9 j h hj
      rw [x5_141, x5_132, hpref j hj] at this
      rw [← this]; congr 1; ring
  · rw [a10 _ (fun j' h1 h2 => by rw [x5_141]; have := hz j' h2; intro e; apply this; rw [e]; ring), x5i,
      Function.update_apply, if_neg (by have := hz 0 (Nat.zero_le _); simpa using this)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma pref_congr (b b' : ℤ → ℤ) (bp : ℤ) (L : ℕ) (h : ∀ i : ℕ, i < L → b (bp + i) = b' (bp + i)) :
    ∀ j, j ≤ L → pref b bp j = pref b' bp j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih => simp only [pref]; rw [ih (by omega), h j (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 8000000 in
lemma stepD_run (BG BG' b : ℕ) (x : MState) (h10 : x.core.ptrs 10 = 0) (h79 : x.core.ptrs 79 = BG)
    (h78 : x.core.ptrs 78 = BG') (hb : x.intMem (x.core.ptrs 146) = b)
    (hpw : x.intMem (x.core.ptrs 146 + 1) = 2 ^ b)
    (hdis : ∀ i j : ℕ, i < b + 3 + BG + BG' → j < b + BG + BG' + 8 → x.core.ptrs 141 + j ≠ x.core.ptrs 132 + i)
    (hdisST : ∀ j : ℕ, j < b + BG + BG' + 8 → x.core.ptrs 141 + j ≠ x.core.ptrs 146 ∧
      x.core.ptrs 141 + j ≠ x.core.ptrs 146 + 1) :
    Runs stepD x (fun y => y.core.mem = x.core.mem ∧ y.core.regs = x.core.regs ∧
      y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q < 132 ∨ (146 < q ∧ q ≠ 147 ∧ q ≠ 151) → y.core.ptrs q = x.core.ptrs q) ∧
      y.core.ptrs 132 = x.core.ptrs 132 + (b + 3 + BG + BG') ∧
      y.core.ptrs 141 = x.core.ptrs 141 + (b + BG + BG' + 8) ∧ y.core.ptrs 146 = x.core.ptrs 146 + 2 ∧
      y.core.ptrs 151 = x.core.ptrs 151 + 1 ∧
      StepAt y.intMem x.intMem BG BG' (x.core.ptrs 141) (x.core.ptrs 132) b ∧
      (∀ z, (∀ j : ℕ, j < b + BG + BG' + 8 → z ≠ x.core.ptrs 141 + j) → y.intMem z = x.intMem z))
      (12 * (b + 3 + BG + BG') + 40) := by
  have hstr : stepD = .seq (ild 140 146) (.seq numLoop (.seq (pin 146) (.seq (ild 147 146) (.seq (ist 141 147)
      (.seq (pin 141) (.seq (pin 146) (.seq (ps 140 3) (.seq numLoop (.seq (pcp 140 79) (.seq numLoop
      (.seq (pcp 140 78) (.seq numLoop (pin 151))))))))))))) := rfl
  rw [hstr]
  refine Runs.ins_pred (i := .integerLoad 140 146) trivial ?_ (by omega)
  set x1 := ains (.integerLoad 140 146) x with hx1
  have n1 := numLoop_run b x1 (by simp [hx1, hb]) (by simp [hx1, h10])
    (fun i j hi hj => by simp only [hx1, ains_iload, Function.update_apply]; exact hdis i j (by omega) (by omega))
  refine Runs.seq_pred n1 (fun y1 hy1 => ?_) (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hy1
  have x1i : x1.intMem = x.intMem := rfl
  have x1p : ∀ q, q ≠ 140 → x1.core.ptrs q = x.core.ptrs q := fun q hq => by simp [hx1, Function.update_apply, hq]
  have y1p : ∀ q, q ≠ 132 → q ≠ 140 → q ≠ 141 → q ≠ 142 → q ≠ 143 → q ≠ 144 → q ≠ 145 →
      y1.core.ptrs q = x.core.ptrs q := fun q b1 b2 b3 b4 b5 b6 b7 => by rw [a5 q b1 b3 b4 b5 b6 b7, x1p q b2]
  have y1_146 : y1.core.ptrs 146 = x.core.ptrs 146 := y1p 146 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine Runs.ins_pred (i := .core (.pinc 146)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .integerLoad 147 146) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .integerStore 141 147) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 141)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 146)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 140 3)) trivial ?_ (by omega)
  set x2 := ains (.core (.pset 140 3)) (ains (.core (.pinc 146)) (ains (.core (.pinc 141))
    (ains (.integerStore 141 147) (ains (.integerLoad 147 146) (ains (.core (.pinc 146)) y1))))) with hx2
  have y1st1 : y1.intMem (x.core.ptrs 146 + 1) = 2 ^ b := by
    rw [a10 _ (fun j hj => by rw [x1p 141 (by decide)]; exact (hdisST j (by omega)).2.symm), x1i, hpw]
  have x2i : x2.intMem = Function.update y1.intMem (x.core.ptrs 141 + b + 1) (2 ^ b) := by
    simp [hx2, Function.update_apply, a7, x1p 141 (by decide), y1_146, y1st1]
  have x2_141 : x2.core.ptrs 141 = x.core.ptrs 141 + b + 2 := by
    simp [hx2, Function.update_apply, a7, x1p 141 (by decide)]; ring
  have x2_132 : x2.core.ptrs 132 = x.core.ptrs 132 + b := by simp [hx2, Function.update_apply, a6, x1p 132 (by decide)]
  have x2_146 : x2.core.ptrs 146 = x.core.ptrs 146 + 2 := by simp [hx2, Function.update_apply, y1_146]; ring
  have x2p : ∀ q, q ≠ 132 → q ≠ 140 → q ≠ 141 → q ≠ 142 → q ≠ 143 → q ≠ 144 → q ≠ 145 → q ≠ 146 → q ≠ 147 →
      x2.core.ptrs q = x.core.ptrs q := fun q b1 b2 b3 b4 b5 b6 b7 b8 b9 => by
    simp only [hx2, ains_pset, ains_pinc, ains_istore, ains_iload, Function.update_apply]
    rw [if_neg b2, if_neg b8, if_neg b3, if_neg b9, if_neg b8]; exact y1p q b1 b2 b3 b4 b5 b6 b7
  -- bits: the region read later is untouched
  have bitsx2 : ∀ i : ℕ, i < b + 3 + BG + BG' → x2.intMem (x.core.ptrs 132 + i) = x.intMem (x.core.ptrs 132 + i) := by
    intro i hi
    rw [x2i, Function.update_apply, if_neg (fun h => hdis i (b + 1) hi (by omega) (by push_cast; linarith)),
      a10 _ (fun j hj => by rw [x1p 141 (by decide)]; exact (hdis i j hi (by omega)).symm), x1i]
  have n2 := numLoop_run 3 x2 (by simp [hx2]) (by simp [hx2, y1p 10 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h10])
    (fun i j hi hj => by rw [x2_141, x2_132]; have := hdis (b + i) (b + 2 + j) (by omega) (by omega);
                         push_cast at this; intro h; apply this; linarith)
  refine Runs.seq_pred n2 (fun y2 hy2 => ?_) (by omega)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hy2
  have y2p : ∀ q, q ≠ 132 → q ≠ 140 → q ≠ 141 → q ≠ 142 → q ≠ 143 → q ≠ 144 → q ≠ 145 → q ≠ 146 → q ≠ 147 →
      y2.core.ptrs q = x.core.ptrs q := fun q b1 b2 b3 b4 b5 b6 b7 b8 b9 => by
    rw [c5 q b1 b3 b4 b5 b6 b7]; exact x2p q b1 b2 b3 b4 b5 b6 b7 b8 b9
  refine Runs.ins_pred (i := .core (.pcopy 140 79)) trivial ?_ (by omega)
  set x3 := ains (.core (.pcopy 140 79)) y2 with hx3
  have x3_141 : x3.core.ptrs 141 = x.core.ptrs 141 + b + 6 := by simp [hx3, Function.update_apply, c7, x2_141]; ring
  have x3_132 : x3.core.ptrs 132 = x.core.ptrs 132 + b + 3 := by simp [hx3, Function.update_apply, c6, x2_132]; try ring
  have bitsx3 : ∀ i : ℕ, i < b + 3 + BG + BG' → x3.intMem (x.core.ptrs 132 + i) = x.intMem (x.core.ptrs 132 + i) := by
    intro i hi
    rw [show x3.intMem = y2.intMem from rfl, c10 _ (fun j hj => by
      rw [x2_141]; intro h; exact hdis i (b + 2 + j) hi (by omega) (by push_cast; linarith)), bitsx2 i hi]
  have n3 := numLoop_run BG x3 (by simp [hx3, y2p 79 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h79])
    (by simp [hx3, y2p 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), h10])
    (fun i j hi hj => by rw [x3_141, x3_132]; have := hdis (b + 3 + i) (b + 6 + j) (by omega) (by omega);
                         push_cast at this; intro h; apply this; linarith)
  refine Runs.seq_pred n3 (fun y3 hy3 => ?_) (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hy3
  have y3p : ∀ q, q ≠ 132 → q ≠ 140 → q ≠ 141 → q ≠ 142 → q ≠ 143 → q ≠ 144 → q ≠ 145 → q ≠ 146 → q ≠ 147 →
      y3.core.ptrs q = x.core.ptrs q := fun q b1 b2 b3 b4 b5 b6 b7 b8 b9 => by
    rw [d5 q b1 b3 b4 b5 b6 b7]; simp [hx3, Function.update_apply, b2]; exact y2p q b1 b2 b3 b4 b5 b6 b7 b8 b9
  refine Runs.ins_pred (i := .core (.pcopy 140 78)) trivial ?_ (by omega)
  set x4 := ains (.core (.pcopy 140 78)) y3 with hx4
  have x4_141 : x4.core.ptrs 141 = x.core.ptrs 141 + b + 7 + BG := by
    simp [hx4, Function.update_apply, d7, x3_141]; ring
  have x4_132 : x4.core.ptrs 132 = x.core.ptrs 132 + b + 3 + BG := by
    simp [hx4, Function.update_apply, d6, x3_132]; try ring
  have bitsx4 : ∀ i : ℕ, i < b + 3 + BG + BG' → x4.intMem (x.core.ptrs 132 + i) = x.intMem (x.core.ptrs 132 + i) := by
    intro i hi
    rw [show x4.intMem = y3.intMem from rfl, d10 _ (fun j hj => by
      rw [x3_141]; intro h; exact hdis i (b + 6 + j) hi (by omega) (by push_cast; linarith)), bitsx3 i hi]
  have n4 := numLoop_run BG' x4 (by simp [hx4, y3p 78 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h78])
    (by simp [hx4, y3p 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), h10])
    (fun i j hi hj => by rw [x4_141, x4_132]; have := hdis (b + 3 + BG + i) (b + 7 + BG + j) (by omega) (by omega);
                         push_cast at this; intro h; apply this; linarith)
  refine Runs.seq_pred n4 (fun y4 hy4 => ?_) (by omega)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hy4
  refine Runs.last (i := .core (.pinc 151)) trivial ?_ (by omega)
  have y4p : ∀ q, q ≠ 132 → q ≠ 140 → q ≠ 141 → q ≠ 142 → q ≠ 143 → q ≠ 144 → q ≠ 145 → q ≠ 146 → q ≠ 147 →
      y4.core.ptrs q = x.core.ptrs q := fun q b1 b2 b3 b4 b5 b6 b7 b8 b9 => by
    rw [e5 q b1 b3 b4 b5 b6 b7]; simp [hx4, Function.update_apply, b2]; exact y3p q b1 b2 b3 b4 b5 b6 b7 b8 b9
  have y4_146 : y4.core.ptrs 146 = x.core.ptrs 146 + 2 := by
    rw [e5 146 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [hx4, Function.update_apply]
    rw [d5 146 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [hx3, Function.update_apply]
    rw [c5 146 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x2_146]
  -- memory chains: y4 ← x4 = y3 ← x3 = y2 ← x2 ← y1 ← x1 = x
  have m43 : ∀ z, (∀ j : ℕ, j ≤ BG' → z ≠ x.core.ptrs 141 + b + 7 + BG + j) → y4.intMem z = y3.intMem z := by
    intro z hz; rw [e10 z (fun j hj => by rw [x4_141]; exact hz j hj)]; rfl
  have m32 : ∀ z, (∀ j : ℕ, j ≤ BG → z ≠ x.core.ptrs 141 + b + 6 + j) → y3.intMem z = y2.intMem z := by
    intro z hz; rw [d10 z (fun j hj => by rw [x3_141]; exact hz j hj)]; rfl
  have m21 : ∀ z, (∀ j : ℕ, j ≤ 3 → z ≠ x.core.ptrs 141 + b + 2 + j) → z ≠ x.core.ptrs 141 + b + 1 →
      y2.intMem z = y1.intMem z := by
    intro z hz hz'; rw [c10 z (fun j hj => by rw [x2_141]; exact hz j hj), x2i, Function.update_apply, if_neg hz']
  have m10 : ∀ z, (∀ j : ℕ, j ≤ b → z ≠ x.core.ptrs 141 + j) → y1.intMem z = x.intMem z := by
    intro z hz; rw [a10 z (fun j hj => by rw [x1p 141 (by decide)]; exact hz j hj)]; rfl
  simp only [ains_pinc]
  refine ⟨e1.trans (d1.trans (c1.trans (by simp [hx2, a1, hx1]))), e2.trans (d2.trans (c2.trans
    (by simp [hx2, a2, hx1]))), e3.trans (d3.trans (c3.trans (by simp [hx2, a3, hx1]))),
    e4.trans (d4.trans (c4.trans (by simp [hx2, a4, hx1]))), fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega)]
    exact y4p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp only [Function.update_apply]; rw [if_neg (by decide), e6, x4_132]; push_cast; ring
  · simp only [Function.update_apply]; rw [if_neg (by decide), e7, x4_141]; push_cast; ring
  · simp only [Function.update_apply]; rw [if_neg (by decide), y4_146]
  · simp [Function.update_apply, y4p 151 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
  · refine ⟨fun j hj => ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · have := a9 j hj; rw [x1p 141 (by decide), x1p 132 (by decide)] at this
      rw [m43 _ (fun j' _ => by omega), m32 _ (fun j' _ => by omega), m21 _ (fun j' _ => by omega) (by omega),
        this]
      rfl
    · rw [m43 _ (fun j' _ => by omega), m32 _ (fun j' _ => by omega),
        c10 _ (fun j' _ => by rw [x2_141]; omega), x2i, Function.update_apply, if_pos rfl]
    · rw [m43 _ (fun j' _ => by omega), m32 _ (fun j' _ => by omega)]
      have := c9 j hj; rw [x2_141, x2_132] at this
      rw [this]
      refine pref_congr _ _ _ 3 (fun i hi => ?_) j hj
      have e : x.core.ptrs 132 + ↑b + ↑i = x.core.ptrs 132 + ↑(b + i) := by push_cast; ring
      rw [e]; exact bitsx2 (b + i) (by omega)
    · rw [m43 _ (fun j' _ => by omega)]
      have := d9 j hj; rw [x3_141, x3_132] at this
      rw [this]
      refine pref_congr _ _ _ BG (fun i hi => ?_) j hj
      have e : x.core.ptrs 132 + ↑b + 3 + ↑i = x.core.ptrs 132 + ↑(b + 3 + i) := by push_cast; ring
      rw [e]; exact bitsx3 (b + 3 + i) (by omega)
    · have := e9 j hj; rw [x4_141, x4_132] at this
      rw [this]
      refine pref_congr _ _ _ BG' (fun i hi => ?_) j hj
      have e : x.core.ptrs 132 + ↑b + 3 + ↑BG + ↑i = x.core.ptrs 132 + ↑(b + 3 + BG + i) := by push_cast; ring
      rw [e]; exact bitsx4 (b + 3 + BG + i) (by omega)
  · show y4.intMem z = _
    have h1 : ∀ j : ℕ, j ≤ BG' → z ≠ x.core.ptrs 141 + ↑b + 7 + ↑BG + ↑j := by
      intro j hj h; have := hz (b + 7 + BG + j) (by omega); push_cast at this; apply this; linarith
    have h2 : ∀ j : ℕ, j ≤ BG → z ≠ x.core.ptrs 141 + ↑b + 6 + ↑j := by
      intro j hj h; have := hz (b + 6 + j) (by omega); push_cast at this; apply this; linarith
    have h3 : ∀ j : ℕ, j ≤ 3 → z ≠ x.core.ptrs 141 + ↑b + 2 + ↑j := by
      intro j hj h; have := hz (b + 2 + j) (by omega); push_cast at this; apply this; linarith
    have h4 : z ≠ x.core.ptrs 141 + ↑b + 1 := by
      intro h; have := hz (b + 1) (by omega); push_cast at this; apply this; linarith
    rw [m43 _ h1, m32 _ h2, m21 _ h3 h4, m10 _ (fun j hj => hz j (by omega))]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
/-- the `ρ` loop writes `n` letters from `2n` bits -/
lemma rho_loop (n : ℕ) (x : MState) (h0 : x.core.ptrs 0 = n) (h155 : x.core.ptrs 155 = 0)
    (hord : x.core.ptrs 132 + 2 * n ≤ x.core.ptrs 141) :
    Runs (.loop 0 155 rhoBody) x (fun y => y.core.mem = x.core.mem ∧ y.core.regs = x.core.regs ∧
      y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q ≠ 132 → q ≠ 141 → q ≠ 152 → q ≠ 153 → q ≠ 154 → q ≠ 155 → y.core.ptrs q = x.core.ptrs q) ∧
      y.core.ptrs 132 = x.core.ptrs 132 + 2 * n ∧ y.core.ptrs 141 = x.core.ptrs 141 + n ∧
      (∀ j : ℕ, j < n → y.intMem (x.core.ptrs 141 + j) =
        2 * x.intMem (x.core.ptrs 132 + 2 * j) + x.intMem (x.core.ptrs 132 + 2 * j + 1)) ∧
      (∀ z, (∀ j : ℕ, j < n → z ≠ x.core.ptrs 141 + j) → y.intMem z = x.intMem z)) (n * 11 + 1) := by
  let Inv : ℕ → MState → Prop := fun i y => y.core.mem = x.core.mem ∧ y.core.regs = x.core.regs ∧
      y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q ≠ 132 → q ≠ 141 → q ≠ 152 → q ≠ 153 → q ≠ 154 → q ≠ 155 → y.core.ptrs q = x.core.ptrs q) ∧
      y.core.ptrs 132 = x.core.ptrs 132 + 2 * i ∧ y.core.ptrs 141 = x.core.ptrs 141 + i ∧ y.core.ptrs 155 = i ∧
      (∀ j : ℕ, j < i → y.intMem (x.core.ptrs 141 + j) =
        2 * x.intMem (x.core.ptrs 132 + 2 * j) + x.intMem (x.core.ptrs 132 + 2 * j + 1)) ∧
      (∀ z, (∀ j : ℕ, j < i → z ≠ x.core.ptrs 141 + j) → y.intMem z = x.intMem z)
  refine (Runs.forLoop (x := 0) (y := 155) Inv n 9
    (fun i y hy => ⟨by rw [hy.2.2.2.2.1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h0], hy.2.2.2.2.2.2.2.1⟩)
    (fun i hi y hy => ?_) x ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ => rfl, by simp, by simp, by simp [h155],
      fun j hj => absurd hj (by omega), fun _ _ => rfl⟩).mono
    (fun w ⟨sT, hT, e⟩ => by
      subst e
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1,
        hT.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2⟩) (le_of_eq (by ring))
  obtain ⟨ym, yr, yo, yd, yp, y132, y141, y155, yW, yZ⟩ := hy
  refine Runs.of_fin (by simp [rhoBody, sq, Stmt2.NoLoop, Plain]) ?_ (by simp [rhoBody, sq, Stmt2.steps])
  have r1 : y.intMem (x.core.ptrs 132 + 2 * i) = x.intMem (x.core.ptrs 132 + 2 * i) :=
    yZ _ (fun j hj => by omega)
  have r2 : y.intMem (x.core.ptrs 132 + 2 * i + 1) = x.intMem (x.core.ptrs 132 + 2 * i + 1) :=
    yZ _ (fun j hj => by omega)
  simp only [rhoBody, sq, Stmt2.fin, ild, pin, pad, ist, ains_iload, ains_pinc, ains_padd, ains_istore, tick_eq]
  refine ⟨ym, yr, yo, yd, fun q a1 a2 a3 a4 a5 a6 => ?_, ?_, ?_, ?_, fun j hj => ?_, fun z hz => ?_⟩
  · simp [Function.update_apply, a1, a2, a3, a4, a5, a6, yp q a1 a2 a3 a4 a5 a6]
  · simp [Function.update_apply, y132]; ring
  · simp [Function.update_apply, y141]; ring
  · simp [Function.update_apply, y155]
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, y141, y132]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with h | h
    · rw [if_neg (by omega)]; exact yW j h
    · subst h; rw [if_pos rfl, r1, show x.core.ptrs 132 + 2 * ↑j + 1 = x.core.ptrs 132 + 2 * ↑j + 1 from rfl, r2]
      ring
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, y141]
    rw [if_neg (by have := hz i (by omega); exact this)]
    exact yZ z (fun j hj => hz j (by omega))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma StepAt_congr {im im' bits bits' : ℤ → ℤ} {BG BG' : ℕ} {w bp : ℤ} {b : ℕ}
    (h : StepAt im bits BG BG' w bp b) (him : ∀ j : ℕ, j < b + BG + BG' + 8 → im' (w + j) = im (w + j))
    (hb : ∀ i : ℕ, i < b + 3 + BG + BG' → bits' (bp + i) = bits (bp + i)) : StepAt im' bits' BG BG' w bp b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun j hj => ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [him j (by omega), h1 j hj]; exact pref_congr _ _ _ b (fun i hi => (hb i (by omega)).symm) j hj
  · have := him (b + 1) (by omega); push_cast at this
    rw [show w + ↑b + 1 = w + (↑b + 1) by ring, this, ← show w + ↑b + 1 = w + (↑b + 1) by ring, h2]
  · have := him (b + 2 + j) (by omega); push_cast at this
    rw [show w + ↑b + 2 + ↑j = w + (↑b + 2 + ↑j) by ring, this, ← show w + ↑b + 2 + ↑j = w + (↑b + 2 + ↑j) by ring,
      h3 j hj]
    exact pref_congr _ _ _ 3 (fun i hi => by
      have := hb (b + i) (by omega); push_cast at this; rw [show bp + ↑b + ↑i = bp + (↑b + ↑i) by ring, this]) j hj
  · have := him (b + 6 + j) (by omega); push_cast at this
    rw [show w + ↑b + 6 + ↑j = w + (↑b + 6 + ↑j) by ring, this, ← show w + ↑b + 6 + ↑j = w + (↑b + 6 + ↑j) by ring,
      h4 j hj]
    exact pref_congr _ _ _ BG (fun i hi => by
      have := hb (b + 3 + i) (by omega); push_cast at this
      rw [show bp + ↑b + 3 + ↑i = bp + (↑b + 3 + ↑i) by ring, this]) j hj
  · have := him (b + 7 + BG + j) (by omega); push_cast at this
    rw [show w + ↑b + 7 + ↑BG + ↑j = w + (↑b + 7 + ↑BG + ↑j) by ring, this,
      ← show w + ↑b + 7 + ↑BG + ↑j = w + (↑b + 7 + ↑BG + ↑j) by ring, h5 j hj]
    exact pref_congr _ _ _ BG' (fun i hi => by
      have := hb (b + 3 + BG + i) (by omega); push_cast at this
      rw [show bp + ↑b + 3 + ↑BG + ↑i = bp + (↑b + 3 + ↑BG + ↑i) by ring, this]) j hj
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma bitOff_succ (k BG BG' s : ℕ) : bitOff k BG BG' (s + 1) = bitOff k BG BG' s + (bsv k s + 3 + BG + BG') := by
  unfold bitOff; rw [Finset.sum_range_succ]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma memOff_succ (k BG BG' s : ℕ) : memOff k BG BG' (s + 1) = memOff k BG BG' s + (bsv k s + BG + BG' + 8) := by
  unfold memOff; rw [Finset.sum_range_succ]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 8000000 in
lemma step_loop (k BG BG' ℓ : ℕ) (x : MState) (h10 : x.core.ptrs 10 = 0) (h79 : x.core.ptrs 79 = BG)
    (h78 : x.core.ptrs 78 = BG') (h122 : x.core.ptrs 122 = ℓ) (h151 : x.core.ptrs 151 = 0)
    (hST : ∀ s < ℓ, x.intMem (x.core.ptrs 146 + 2 * s) = bsv k s ∧
      x.intMem (x.core.ptrs 146 + 2 * s + 1) = 2 ^ bsv k s)
    (hord1 : x.core.ptrs 132 + bitOff k BG BG' ℓ ≤ x.core.ptrs 141)
    (hord2 : x.core.ptrs 146 + 2 * ℓ ≤ x.core.ptrs 141) :
    Runs (.loop 122 151 stepD) x (fun y => y.core.mem = x.core.mem ∧ y.core.regs = x.core.regs ∧
      y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q < 132 ∨ (146 < q ∧ q ≠ 147 ∧ q ≠ 151) → y.core.ptrs q = x.core.ptrs q) ∧
      y.core.ptrs 132 = x.core.ptrs 132 + bitOff k BG BG' ℓ ∧
      y.core.ptrs 141 = x.core.ptrs 141 + memOff k BG BG' ℓ ∧
      (∀ s < ℓ, StepAt y.intMem x.intMem BG BG' (x.core.ptrs 141 + memOff k BG BG' s)
        (x.core.ptrs 132 + bitOff k BG BG' s) (bsv k s)) ∧
      (∀ z, z < x.core.ptrs 141 ∨ x.core.ptrs 141 + memOff k BG BG' ℓ ≤ z → y.intMem z = x.intMem z))
      (∑ s ∈ Finset.range ℓ, (stepCost k BG BG' s + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun i y => y.core.mem = x.core.mem ∧ y.core.regs = x.core.regs ∧
      y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q < 132 ∨ (146 < q ∧ q ≠ 147 ∧ q ≠ 151) → y.core.ptrs q = x.core.ptrs q) ∧
      y.core.ptrs 151 = i ∧ y.core.ptrs 146 = x.core.ptrs 146 + 2 * i ∧
      y.core.ptrs 132 = x.core.ptrs 132 + bitOff k BG BG' i ∧
      y.core.ptrs 141 = x.core.ptrs 141 + memOff k BG BG' i ∧
      (∀ s < i, StepAt y.intMem x.intMem BG BG' (x.core.ptrs 141 + memOff k BG BG' s)
        (x.core.ptrs 132 + bitOff k BG BG' s) (bsv k s)) ∧
      (∀ z, z < x.core.ptrs 141 ∨ x.core.ptrs 141 + memOff k BG BG' i ≤ z → y.intMem z = x.intMem z)
  have bo_mono : ∀ a b, a ≤ b → bitOff k BG BG' a ≤ bitOff k BG BG' b := by
    intro a b h; unfold bitOff
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) (fun _ _ _ => Nat.zero_le _)
  refine (Runs.loopV (x := 122) (y := 151) Inv ℓ (stepCost k BG BG')
    (fun i hi y hy => ⟨?_, ?_⟩) (fun y hy => ?_) x ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, by simp [h151], by simp,
      by simp [bitOff], by simp [memOff], fun s hs => absurd hs (by omega), fun _ _ => rfl⟩).mono
    (fun w ⟨sT, hT, e⟩ => by
      subst e
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.1,
        hT.2.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.2⟩) le_rfl
  · obtain ⟨-, -, -, -, yp, y151, -⟩ := hy
    rw [yp 122 (by omega), h122, y151]; exact_mod_cast not_le.2 hi
  · obtain ⟨ym, yr, yo, yd, yp, y151, y146, y132, y141, yS, yZ⟩ := hy
    have hbi := bo_mono (i + 1) ℓ (by omega)
    rw [bitOff_succ] at hbi
    have hstep := stepD_run BG BG' (bsv k i) (tick y) (by simp [yp 10 (by omega), h10])
      (by simp [yp 79 (by omega), h79]) (by simp [yp 78 (by omega), h78])
      (by simp only [tick_ptrs, tick_intMem, y146]; rw [yZ _ (Or.inl (by omega))]; exact (hST i hi).1)
      (by simp only [tick_ptrs, tick_intMem, y146]; rw [yZ _ (Or.inl (by omega))]; exact (hST i hi).2)
      (fun a b' ha hb' => by simp only [tick_ptrs, y141, y132]; omega)
      (fun j hj => by simp only [tick_ptrs, y141, y146]; constructor <;> omega)
    refine hstep.mono (fun z hz => ?_) le_rfl
    obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, zS, zZ⟩ := hz
    simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs, tick_output, tick_durations] at *
    refine ⟨z1.trans ym, z2.trans yr, z3.trans yo, z4.trans yd, fun q hq => (z5 q hq).trans (yp q hq), ?_, ?_, ?_, ?_,
      fun s hs => ?_, fun w hw => ?_⟩
    · show z.core.ptrs 151 = _; rw [z9, y151]; push_cast; ring
    · show z.core.ptrs 146 = _; rw [z8, y146]; push_cast; ring
    · show z.core.ptrs 132 = _; rw [z6, y132, bitOff_succ]; push_cast; ring
    · show z.core.ptrs 141 = _; rw [z7, y141, memOff_succ]; push_cast; ring
    · show StepAt z.intMem _ _ _ _ _ _
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hs) with h | h
      · refine StepAt_congr (yS s h) (fun j hj => ?_) (fun _ _ => rfl)
        have hmo : memOff k BG BG' s + (bsv k s + BG + BG' + 8) ≤ memOff k BG BG' i := by
          rw [← memOff_succ]; unfold memOff
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) (fun _ _ _ => Nat.zero_le _)
        exact zZ _ (fun j' hj' => by rw [y141]; omega)
      · subst h
        rw [← y141, ← y132]
        refine StepAt_congr zS (fun _ _ => rfl) (fun a ha => ?_)
        rw [y132]; exact (yZ _ (Or.inl (by omega))).symm
    · show z.intMem w = _
      rcases hw with hw | hw
      · rw [zZ w (fun j hj => by rw [y141]; omega)]; exact yZ w (Or.inl hw)
      · rw [memOff_succ] at hw
        rw [zZ w (fun j hj => by rw [y141]; omega)]; exact yZ w (Or.inr (by omega))
  · obtain ⟨-, -, -, -, yp, y151, -⟩ := hy
    rw [yp 122 (by omega), h122, y151]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 8000000 in
lemma blockD_run (n k BG BG' ℓ : ℕ) (f : ℝ) (x : MState) (h0 : x.core.ptrs 0 = n) (h10 : x.core.ptrs 10 = 0)
    (h79 : x.core.ptrs 79 = BG) (h78 : x.core.ptrs 78 = BG') (h122 : x.core.ptrs 122 = ℓ) (h72 : x.core.regs 72 = f)
    (hST : ∀ s < ℓ, x.intMem (x.core.ptrs 156 + 2 * s) = bsv k s ∧
      x.intMem (x.core.ptrs 156 + 2 * s + 1) = 2 ^ bsv k s)
    (hord1 : x.core.ptrs 132 + bbits n k BG BG' ℓ ≤ x.core.ptrs 121)
    (hord2 : x.core.ptrs 156 + 2 * ℓ ≤ x.core.ptrs 121) :
    Runs blockD x (fun y => y.core.regs = x.core.regs ∧ y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q < 121 ∨ (q = 122 ∨ q = 156) ∨ 157 < q → y.core.ptrs q = x.core.ptrs q) ∧
      y.core.ptrs 121 = x.core.ptrs 121 + bsz n k BG BG' ℓ ∧
      y.core.ptrs 132 = x.core.ptrs 132 + bbits n k BG BG' ℓ ∧ y.core.ptrs 123 = x.core.ptrs 123 + 1 ∧
      BlockAt y.intMem y.core.mem x.intMem n k BG BG' ℓ f (x.core.ptrs 121) (x.core.ptrs 132) ∧
      (∀ z, z < x.core.ptrs 121 ∨ x.core.ptrs 121 + bsz n k BG BG' ℓ ≤ z → y.intMem z = x.intMem z) ∧
      (∀ z, z ≠ x.core.ptrs 121 → y.core.mem z = x.core.mem z))
      (11 * n + 1 + (∑ s ∈ Finset.range ℓ, (stepCost k BG BG' s + 2) + 1) + 9) := by
  have hstr : blockD = .seq (ist 121 122) (.seq (rst 121 72) (.seq (pcp 141 121) (.seq (pin 141) (.seq (ps 155 0)
      (.seq (.loop 0 155 rhoBody) (.seq (pcp 146 156) (.seq (ps 151 0) (.seq (.loop 122 151 stepD)
      (.seq (pcp 121 141) (pin 123)))))))))) := rfl
  rw [hstr]
  have hb0 : bbits n k BG BG' ℓ = 2 * n + bitOff k BG BG' ℓ := rfl
  refine Runs.ins_pred (i := .integerStore 121 122) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.store 121 72)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 141 121)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 141)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 155 0)) trivial ?_ (by omega)
  set x5 := ains (.core (.pset 155 0)) (ains (.core (.pinc 141)) (ains (.core (.pcopy 141 121))
    (ains (.core (.store 121 72)) (ains (.integerStore 121 122) x)))) with hx5
  have x5i : x5.intMem = Function.update x.intMem (x.core.ptrs 121) ℓ := by simp [hx5, h122]
  have x5m : x5.core.mem = Function.update x.core.mem (x.core.ptrs 121) f := by simp [hx5, h72]
  have x5_141 : x5.core.ptrs 141 = x.core.ptrs 121 + 1 := by simp [hx5, Function.update_apply]
  have x5_132 : x5.core.ptrs 132 = x.core.ptrs 132 := by simp [hx5, Function.update_apply]
  have hr := rho_loop n x5 (by simp [hx5, Function.update_apply, h0]) (by simp [hx5])
    (by rw [x5_141, x5_132]; omega)
  refine Runs.seq_pred hr (fun y1 hy1 => ?_) (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hy1
  refine Runs.ins_pred (i := .core (.pcopy 146 156)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 151 0)) trivial ?_ (by omega)
  set x7 := ains (.core (.pset 151 0)) (ains (.core (.pcopy 146 156)) y1) with hx7
  have y1p : ∀ q, q ≠ 132 → q ≠ 141 → q ≠ 152 → q ≠ 153 → q ≠ 154 → q ≠ 155 → y1.core.ptrs q = x.core.ptrs q := by
    intro q b1 b2 b3 b4 b5 b6; rw [a5 q b1 b2 b3 b4 b5 b6]; simp [hx5, Function.update_apply, b2, b6]
  have x7i : x7.intMem = y1.intMem := rfl
  have x7_156 : x7.core.ptrs 146 = x.core.ptrs 156 := by
    simp [hx7, Function.update_apply, y1p 156 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
  have x7_132 : x7.core.ptrs 132 = x.core.ptrs 132 + 2 * n := by simp [hx7, Function.update_apply, a6, x5_132]
  have x7_141 : x7.core.ptrs 141 = x.core.ptrs 121 + 1 + n := by simp [hx7, Function.update_apply, a7, x5_141]
  -- reads below the block are unchanged
  have low : ∀ z, z < x.core.ptrs 121 → x7.intMem z = x.intMem z := by
    intro z hz; rw [x7i, a9 z (fun j hj => by rw [x5_141]; omega), x5i, Function.update_apply, if_neg (by omega)]
  have hs := step_loop k BG BG' ℓ x7 (by simp [hx7, Function.update_apply, y1p 10 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), h10])
    (by simp [hx7, Function.update_apply, y1p 79 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), h79])
    (by simp [hx7, Function.update_apply, y1p 78 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), h78])
    (by simp [hx7, Function.update_apply, y1p 122 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), h122])
    (by simp [hx7])
    (fun s hs' => by rw [x7_156, low _ (by omega), low _ (by omega)]; exact hST s hs')
    (by rw [x7_132, x7_141]; omega) (by rw [x7_156, x7_141]; omega)
  refine Runs.seq_pred hs (fun y2 hy2 => ?_) (by omega)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hy2
  refine Runs.ins_pred (i := .core (.pcopy 121 141)) trivial ?_ (by omega)
  refine Runs.last (i := .core (.pinc 123)) trivial ?_ (by omega)
  have y2p : ∀ q, q < 121 ∨ (q = 122 ∨ q = 156) ∨ 157 < q → y2.core.ptrs q = x.core.ptrs q := by
    intro q hq
    rw [c5 q (by omega)]; simp only [hx7, ains_pset, ains_pcopy, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]; exact y1p q (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have y2_123 : y2.core.ptrs 123 = x.core.ptrs 123 := by
    rw [c5 123 (by omega)]; simp only [hx7, ains_pset, ains_pcopy, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]; exact y1p 123 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hbsz : bsz n k BG BG' ℓ = 1 + n + memOff k BG BG' ℓ := rfl
  simp only [ains_pcopy, ains_pinc]
  refine ⟨c2.trans (by simp [hx7, a2, hx5]), c3.trans (by simp [hx7, a3, hx5]), c4.trans (by simp [hx7, a4, hx5]),
    fun q hq => ?_, ?_, ?_, ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)]; exact y2p q hq
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; rw [c7, x7_141, hbsz]; push_cast; ring
  · simp only [Function.update_apply]; rw [if_neg (by decide), if_neg (by decide), c6, x7_132, hb0]; push_cast; ring
  · simp only [Function.update_apply, ↓reduceIte, Nat.reduceEqDiff]; rw [y2_123]
  · refine ⟨?_, ?_, fun j hj => ?_, fun s hs => ?_⟩
    · rw [c9 _ (Or.inl (by rw [x7_141]; omega)), x7i, a9 _ (fun j hj => by rw [x5_141]; omega), x5i,
        Function.update_apply, if_pos rfl]
    · rw [c1]; simp [hx7, a1, x5m]
    · rw [c9 _ (Or.inl (by rw [x7_141]; omega)), x7i]
      have := a8 j hj
      rw [x5_141, x5_132, x5i] at this
      rw [show x.core.ptrs 121 + 1 + ↑j = x.core.ptrs 121 + 1 + ↑j from rfl, this]
      rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega)]
    · have := c8 s hs
      rw [x7_141, x7_132] at this
      refine StepAt_congr this (fun _ _ => rfl) (fun i hi => ?_)
      have hbo : bitOff k BG BG' s + (bsv k s + 3 + BG + BG') ≤ bitOff k BG BG' ℓ := by
        rw [← bitOff_succ]; unfold bitOff
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hs) (fun _ _ _ => Nat.zero_le _)
      exact (low _ (by omega)).symm
  · show y2.intMem z = _
    rcases hz with hz | hz
    · rw [c9 z (Or.inl (by rw [x7_141]; omega)), x7i, a9 z (fun j hj => by rw [x5_141]; omega), x5i,
        Function.update_apply, if_neg (by omega)]
    · rw [hbsz] at hz
      rw [c9 z (Or.inr (by rw [x7_141]; push_cast at hz ⊢; omega)), x7i, a9 z (fun j hj => by rw [x5_141]; omega),
        x5i, Function.update_apply, if_neg (by omega)]
  · show y2.core.mem z = _
    rw [c1]; simp [hx7, a1, x5m, Function.update_apply, hz]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma BlockAt_congr {im im' bits bits' : ℤ → ℤ} {rm rm' : ℤ → ℝ} {n k BG BG' ℓ : ℕ} {f : ℝ} {blk bo : ℤ}
    (h : BlockAt im rm bits n k BG BG' ℓ f blk bo)
    (him : ∀ j : ℕ, j < bsz n k BG BG' ℓ → im' (blk + j) = im (blk + j)) (hrm : rm' blk = rm blk)
    (hb : ∀ i : ℕ, i < bbits n k BG BG' ℓ → bits' (bo + i) = bits (bo + i)) :
    BlockAt im' rm' bits' n k BG BG' ℓ f blk bo := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hbsz : bsz n k BG BG' ℓ = 1 + n + memOff k BG BG' ℓ := rfl
  have hbb : bbits n k BG BG' ℓ = 2 * n + bitOff k BG BG' ℓ := rfl
  refine ⟨?_, by rw [hrm, h2], fun j hj => ?_, fun s hs => ?_⟩
  · have := him 0 (by omega); simp at this; rw [this, h1]
  · have e1 := him (1 + j) (by omega); push_cast at e1
    rw [show blk + 1 + ↑j = blk + (1 + ↑j) by ring, e1, ← show blk + 1 + ↑j = blk + (1 + ↑j) by ring, h3 j hj]
    have e2 := hb (2 * j) (by omega); have e3 := hb (2 * j + 1) (by omega); push_cast at e2 e3
    rw [e2, ← add_assoc] at *; rw [e3]
  · have hmo : memOff k BG BG' s + (bsv k s + BG + BG' + 8) ≤ memOff k BG BG' ℓ := by
      rw [← memOff_succ]; unfold memOff
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hs) (fun _ _ _ => Nat.zero_le _)
    have hbo : bitOff k BG BG' s + (bsv k s + 3 + BG + BG') ≤ bitOff k BG BG' ℓ := by
      rw [← bitOff_succ]; unfold bitOff
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hs) (fun _ _ _ => Nat.zero_le _)
    refine StepAt_congr (h4 s hs) (fun j hj => ?_) (fun i hi => ?_)
    · have := him (1 + n + memOff k BG BG' s + j) (by omega); push_cast at this
      rw [show blk + 1 + ↑n + ↑(memOff k BG BG' s) + ↑j = blk + (1 + ↑n + ↑(memOff k BG BG' s) + ↑j) by ring, this]
      try (congr 1; ring)
    · have := hb (2 * n + bitOff k BG BG' s + i) (by omega); push_cast at this
      rw [show bo + 2 * ↑n + ↑(bitOff k BG BG' s) + ↑i = bo + (2 * ↑n + ↑(bitOff k BG BG' s) + ↑i) by ring, this]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 8000000 in
lemma levelD_run (n k BG BG' ℓ M : ℕ) (f : ℝ) (x : MState) (h0 : x.core.ptrs 0 = n) (h10 : x.core.ptrs 10 = 0)
    (h79 : x.core.ptrs 79 = BG) (h78 : x.core.ptrs 78 = BG') (h122 : x.core.ptrs 122 + 1 = ℓ)
    (hM : x.intMem (x.core.ptrs 76 + ℓ) = M) (hf : x.core.mem (x.core.ptrs 76 + ℓ) = f)
    (hLT : x.core.ptrs 76 + ℓ < x.core.ptrs 121)
    (hST : ∀ s < ℓ, x.intMem (x.core.ptrs 156 + 2 * s) = bsv k s ∧
      x.intMem (x.core.ptrs 156 + 2 * s + 1) = 2 ^ bsv k s)
    (hord1 : x.core.ptrs 132 + M * bbits n k BG BG' ℓ ≤ x.core.ptrs 121)
    (hord2 : x.core.ptrs 156 + 2 * ℓ ≤ x.core.ptrs 121) :
    Runs levelD x (fun y => y.core.regs 72 = f ∧ y.output = x.output ∧ y.durations = x.durations ∧
      (∀ q, q < 121 ∨ q = 156 ∨ 158 < q → y.core.ptrs q = x.core.ptrs q) ∧ y.core.ptrs 122 = ℓ ∧
      (∀ q, q ≠ 72 → y.core.regs q = x.core.regs q) ∧
      y.core.ptrs 121 = x.core.ptrs 121 + M * bsz n k BG BG' ℓ ∧
      y.core.ptrs 132 = x.core.ptrs 132 + M * bbits n k BG BG' ℓ ∧
      (∀ i' < M, BlockAt y.intMem y.core.mem x.intMem n k BG BG' ℓ f (x.core.ptrs 121 + i' * bsz n k BG BG' ℓ)
        (x.core.ptrs 132 + i' * bbits n k BG BG' ℓ)) ∧
      (∀ z, z < x.core.ptrs 121 ∨ x.core.ptrs 121 + M * bsz n k BG BG' ℓ ≤ z → y.intMem z = x.intMem z) ∧
      (∀ z, (∀ i' < M, z ≠ x.core.ptrs 121 + i' * bsz n k BG BG' ℓ) → y.core.mem z = x.core.mem z))
      (5 + (M * (blockCost n k BG BG' ℓ + 2) + 1)) := by
  have hstr : levelD = .seq (pin 122) (.seq (pad 157 76 122) (.seq (ild 158 157) (.seq (rld 72 157) (.seq (ps 123 0)
      (.loop 158 123 blockD))))) := rfl
  rw [hstr]
  refine Runs.ins_pred (i := .core (.pinc 122)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 157 76 122) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .integerLoad 158 157) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.load 72 157)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 123 0)) trivial ?_ (by omega)
  set x5 := ains (.core (.pset 123 0)) (ains (.core (.load 72 157)) (ains (.integerLoad 158 157)
    (ains (.pointerAdd 157 76 122) (ains (.core (.pinc 122)) x)))) with hx5
  have x5i : x5.intMem = x.intMem := rfl
  have x5m : x5.core.mem = x.core.mem := rfl
  have x5p : ∀ q, q ≠ 122 → q ≠ 123 → q ≠ 157 → q ≠ 158 → x5.core.ptrs q = x.core.ptrs q := by
    intro q a1 a2 a3 a4; simp [hx5, Function.update_apply, a1, a2, a3, a4]
  have x5_122 : x5.core.ptrs 122 = ℓ := by simp [hx5, Function.update_apply]; omega
  have x5_158 : x5.core.ptrs 158 = M := by
    simp [hx5, Function.update_apply]; rw [← hM]; congr 1; omega
  have x5_72 : x5.core.regs 72 = f := by
    simp [hx5, Function.update_apply]; rw [← hf]; congr 1; omega
  refine (Runs.forLoop (x := 158) (y := 123) (lvInv n k BG BG' ℓ f x5) M (blockCost n k BG BG' ℓ)
    (fun i y hy => ⟨by rw [hy.2.2.2.1 158 (by omega), x5_158], hy.2.2.2.2.1⟩) (fun i hi y hy => ?_) x5
    ⟨rfl, rfl, rfl, fun _ _ => rfl, by simp [hx5], by simp, by simp, fun i' hi' => absurd hi' (by omega),
      fun _ _ => rfl, fun _ _ => rfl⟩).mono (fun w ⟨sT, hT, e⟩ => ?_) (by omega)
  · obtain ⟨yr, yo, yd, yp, y123, y121, y132, yB, yZ, yM⟩ := hy
    have hb := blockD_run n k BG BG' ℓ f (tick y)
      (by simp [yp 0 (by omega), x5p 0 (by omega) (by omega) (by omega) (by omega), h0])
      (by simp [yp 10 (by omega), x5p 10 (by omega) (by omega) (by omega) (by omega), h10])
      (by simp [yp 79 (by omega), x5p 79 (by omega) (by omega) (by omega) (by omega), h79])
      (by simp [yp 78 (by omega), x5p 78 (by omega) (by omega) (by omega) (by omega), h78])
      (by simp [yp 122 (by omega), x5_122]) (by simp [yr, x5_72])
      (fun s hs => by
        simp only [tick_ptrs, tick_intMem]
        rw [yp 156 (by omega), x5p 156 (by omega) (by omega) (by omega) (by omega),
          yZ _ (Or.inl (by rw [x5p 121 (by omega) (by omega) (by omega) (by omega)]; omega)),
          yZ _ (Or.inl (by rw [x5p 121 (by omega) (by omega) (by omega) (by omega)]; omega)), x5i]
        exact hST s hs)
      (by simp only [tick_ptrs]; rw [y132, y121, x5p 132 (by omega) (by omega) (by omega) (by omega),
            x5p 121 (by omega) (by omega) (by omega) (by omega)]
          have : (i : ℤ) * bbits n k BG BG' ℓ + bbits n k BG BG' ℓ ≤ M * bbits n k BG BG' ℓ := by
            have := Nat.mul_le_mul_right (bbits n k BG BG' ℓ) (show i + 1 ≤ M by omega)
            push_cast at this ⊢; linarith
          have : (0 : ℤ) ≤ i * bsz n k BG BG' ℓ := by positivity
          omega)
      (by simp only [tick_ptrs]; rw [y121, yp 156 (by omega), x5p 156 (by omega) (by omega) (by omega) (by omega),
            x5p 121 (by omega) (by omega) (by omega) (by omega)]
          have : (0 : ℤ) ≤ i * bsz n k BG BG' ℓ := by positivity
          omega)
    refine hb.mono (fun z hz => ?_) le_rfl
    obtain ⟨z1, z2, z3, z4, z5, z6, z7, zB, zZ, zM⟩ := hz
    simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs, tick_output, tick_durations] at *
    have bsz0 : 0 < bsz n k BG BG' ℓ := by unfold bsz; omega
    have x5_121 := x5p 121 (by omega) (by omega) (by omega) (by omega)
    have x5_132 := x5p 132 (by omega) (by omega) (by omega) (by omega)
    refine ⟨z1.trans yr, z2.trans yo, z3.trans yd, fun q hq => ?_, ?_, ?_, ?_, fun i' hi' => ?_, fun w hw => ?_,
      fun w hw => ?_⟩
    · show z.core.ptrs q = _
      rw [z4 q (by omega)]; exact yp q hq
    · show z.core.ptrs 123 = _; rw [z7, y123]; push_cast; ring
    · show z.core.ptrs 121 = _; rw [z5, y121]; push_cast; ring
    · show z.core.ptrs 132 = _; rw [z6, y132]; push_cast; ring
    · show BlockAt z.intMem z.core.mem _ _ _ _ _ _ _ _ _
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi') with h | h
      · have hle : (i' : ℤ) * bsz n k BG BG' ℓ + bsz n k BG BG' ℓ ≤ i * bsz n k BG BG' ℓ := by
          have := Nat.mul_le_mul_right (bsz n k BG BG' ℓ) (show i' + 1 ≤ i by omega); push_cast at this ⊢; linarith
        refine BlockAt_congr (yB i' h) (fun j hj => zZ _ (Or.inl (by rw [y121]; omega)))
          (zM _ (by rw [y121]; omega)) (fun _ _ => rfl)
      · subst h
        rw [← y121, ← y132]
        refine BlockAt_congr zB (fun _ _ => rfl) rfl (fun a ha => ?_)
        rw [y132]
        have : (i' : ℤ) * bbits n k BG BG' ℓ + bbits n k BG BG' ℓ ≤ M * bbits n k BG BG' ℓ := by
          have := Nat.mul_le_mul_right (bbits n k BG BG' ℓ) (show i' + 1 ≤ M by omega); push_cast at this ⊢; linarith
        rw [yZ _ (Or.inl (by rw [x5_121, x5_132] at *; omega))]
    · show z.intMem w = _
      rcases hw with hw | hw
      · have : (0:ℤ) ≤ i * bsz n k BG BG' ℓ := by positivity
        rw [zZ w (Or.inl (by rw [y121]; omega)), yZ w (Or.inl hw)]
      · rw [zZ w (Or.inr (by rw [y121]; push_cast at hw; linarith)), yZ w (Or.inr (by push_cast at hw; linarith))]
    · show z.core.mem w = _
      rw [zM w (by rw [y121]; exact hw i (by omega)), yM w (fun i' hi' => hw i' (by omega))]
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
    subst e
    refine ⟨by rw [show (tick sT).core.regs = sT.core.regs from rfl, t1, x5_72], t2, t3, fun q hq => ?_, ?_,
      fun q hq => ?_, t6, t7, fun i' hi' => t8 i' hi', fun z hz => t9 z hz, fun z hz => t10 z hz⟩
    · show sT.core.ptrs q = _
      rw [t4 q (by omega), x5p q (by omega) (by omega) (by omega) (by omega)]
    · show sT.core.ptrs 122 = _; rw [t4 122 (by omega), x5_122]
    · show sT.core.regs q = _; rw [t1]; simp [hx5, Function.update_apply, hq]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma bitBase_succ (n k BG BG' : ℕ) (ml : ℕ → ℕ) (b0 : ℤ) (L : ℕ) :
    bitBase n k BG BG' ml b0 (L + 1) = bitBase n k BG BG' ml b0 L + ml (L + 1) * bbits n k BG BG' (L + 1) := by
  unfold bitBase; rw [Finset.sum_range_succ]; push_cast; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma blkBase_succ (n k BG BG' : ℕ) (ml : ℕ → ℕ) (B0 : ℤ) (L : ℕ) :
    blkBase n k BG BG' ml B0 (L + 1) = blkBase n k BG BG' ml B0 L + ml (L + 1) * bsz n k BG BG' (L + 1) := by
  unfold blkBase; rw [Finset.sum_range_succ]; push_cast; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma bitBase_mono (n k BG BG' : ℕ) (ml : ℕ → ℕ) (b0 : ℤ) {a b : ℕ} (h : a ≤ b) :
    bitBase n k BG BG' ml b0 a ≤ bitBase n k BG BG' ml b0 b := by
  unfold bitBase
  have : ∑ l ∈ Finset.range a, ml (l + 1) * bbits n k BG BG' (l + 1) ≤
      ∑ l ∈ Finset.range b, ml (l + 1) * bbits n k BG BG' (l + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) (fun _ _ _ => Nat.zero_le _)
  push_cast at this ⊢; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma blkBase_mono (n k BG BG' : ℕ) (ml : ℕ → ℕ) (B0 : ℤ) {a b : ℕ} (h : a ≤ b) :
    blkBase n k BG BG' ml B0 a ≤ blkBase n k BG BG' ml B0 b := by
  unfold blkBase
  have : ∑ l ∈ Finset.range a, ml (l + 1) * bsz n k BG BG' (l + 1) ≤
      ∑ l ∈ Finset.range b, ml (l + 1) * bsz n k BG BG' (l + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) (fun _ _ _ => Nat.zero_le _)
  push_cast at this ⊢; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
set_option maxHeartbeats 8000000 in
lemma rd3_step (n k BG BG' Γ : ℕ) (ml : ℕ → ℕ) (fl : ℕ → ℝ) (x : MState) (h0 : x.core.ptrs 0 = n)
    (h10 : x.core.ptrs 10 = 0) (h79 : x.core.ptrs 79 = BG) (h78 : x.core.ptrs 78 = BG')
    (hLT : ∀ l, 1 ≤ l → l ≤ Γ → x.intMem (x.core.ptrs 76 + l) = ml l ∧ x.core.mem (x.core.ptrs 76 + l) = fl l)
    (hLTo : x.core.ptrs 76 + Γ < x.core.ptrs 121)
    (hST : ∀ s < Γ, x.intMem (x.core.ptrs 156 + 2 * s) = bsv k s ∧
      x.intMem (x.core.ptrs 156 + 2 * s + 1) = 2 ^ bsv k s)
    (hSTo : x.core.ptrs 156 + 2 * Γ ≤ x.core.ptrs 121)
    (hbits : bitBase n k BG BG' ml (x.core.ptrs 132) Γ ≤ x.core.ptrs 121)
    (L : ℕ) (hL : L < Γ) (y : MState) (hy : rd3Inv n k BG BG' ml fl x L y) :
    Runs levelD (tick y) (fun z => rd3Inv n k BG BG' ml fl x (L + 1) (tick z)) (lvlCost n k BG BG' ml L) := by
  obtain ⟨yo, yd, yr, yp, y122, y121, y132, yB, yZ, yM⟩ := hy
  have hB0 : x.core.ptrs 121 ≤ blkBase n k BG BG' ml (x.core.ptrs 121) L := by
    unfold blkBase; have : (0 : ℤ) ≤ ↑(∑ l ∈ Finset.range L, ml (l + 1) * bsz n k BG BG' (l + 1)) := by positivity
    linarith
  have hbb := bitBase_mono n k BG BG' ml (x.core.ptrs 132) (show L + 1 ≤ Γ by omega)
  rw [bitBase_succ] at hbb
  have hl := levelD_run n k BG BG' (L + 1) (ml (L + 1)) (fl (L + 1)) (tick y)
    (by simp [yp 0 (by omega), h0]) (by simp [yp 10 (by omega), h10]) (by simp [yp 79 (by omega), h79])
    (by simp [yp 78 (by omega), h78]) (by simp [y122])
    (by simp only [tick_ptrs, tick_intMem]; rw [yp 76 (by omega), yZ _ (Or.inl (by push_cast; omega))]
        exact_mod_cast (hLT (L + 1) (by omega) (by omega)).1)
    (by simp only [tick_ptrs, tick_mem]; rw [yp 76 (by omega), yM _ (by push_cast; omega)]
        exact_mod_cast (hLT (L + 1) (by omega) (by omega)).2)
    (by simp only [tick_ptrs]; rw [yp 76 (by omega), y121]; push_cast; omega)
    (fun s hs => by
      simp only [tick_ptrs, tick_intMem]
      rw [yp 156 (by omega), yZ _ (Or.inl (by omega)), yZ _ (Or.inl (by omega))]
      exact hST s (by omega))
    (by simp only [tick_ptrs]; rw [y132, y121]; omega)
    (by simp only [tick_ptrs]; rw [yp 156 (by omega), y121]; omega)
  refine hl.mono (fun z hz => ?_) (by unfold lvlCost; omega)
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, zB, zZ, zM⟩ := hz
  simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs, tick_output, tick_durations] at *
  have hbsz0 : ∀ l, 0 < bsz n k BG BG' l := fun l => by unfold bsz; omega
  have hnn : ∀ i' : ℕ, (0:ℤ) ≤ i' * bsz n k BG BG' (L + 1) := fun i' => by positivity
  refine ⟨z2.trans yo, z3.trans yd, fun q hq => ?_, fun q hq => ?_, ?_, ?_, ?_, fun l hl i hi => ?_,
    fun w hw => ?_, fun w hw => ?_⟩
  · show z.core.regs q = _; rw [z6 q hq]; exact yr q hq
  · show z.core.ptrs q = _; rw [z4 q hq]; exact yp q hq
  · show z.core.ptrs 122 = _; rw [z5]
  · show z.core.ptrs 121 = _; rw [z7, y121, blkBase_succ]
  · show z.core.ptrs 132 = _; rw [z8, y132, bitBase_succ]
  · show BlockAt z.intMem z.core.mem _ _ _ _ _ _ _ _ _
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hl) with h | h
    · have hBl := blkBase_mono n k BG BG' ml (x.core.ptrs 121) (show l + 1 ≤ L by omega)
      rw [blkBase_succ] at hBl
      have hil : (i : ℤ) * bsz n k BG BG' (l + 1) + bsz n k BG BG' (l + 1) ≤ ml (l + 1) * bsz n k BG BG' (l + 1) := by
        have := Nat.mul_le_mul_right (bsz n k BG BG' (l + 1)) (show i + 1 ≤ ml (l + 1) by omega)
        push_cast at this ⊢; linarith
      refine BlockAt_congr (yB l h i hi) (fun j hj => ?_) ?_ (fun _ _ => rfl)
      · exact zZ _ (Or.inl (by rw [y121]; omega))
      · exact zM _ (fun i' hi' => by rw [y121]; have := hnn i'; have := hbsz0 (l + 1); omega)
    · subst h
      rw [← y121, ← y132]
      refine BlockAt_congr (zB i hi) (fun _ _ => rfl) rfl (fun a ha => ?_)
      have hia : (i : ℤ) * bbits n k BG BG' (l + 1) + bbits n k BG BG' (l + 1) ≤
          ml (l + 1) * bbits n k BG BG' (l + 1) := by
        have := Nat.mul_le_mul_right (bbits n k BG BG' (l + 1)) (show i + 1 ≤ ml (l + 1) by omega)
        push_cast at this ⊢; linarith
      rw [y132]
      exact (yZ _ (Or.inl (by omega))).symm
  · show z.intMem w = _
    rcases hw with hw | hw
    · rw [zZ w (Or.inl (by rw [y121]; omega)), yZ w (Or.inl hw)]
    · rw [blkBase_succ] at hw
      rw [zZ w (Or.inr (by rw [y121]; push_cast at hw ⊢; omega)), yZ w (Or.inr (by
        have : (0:ℤ) ≤ ↑(ml (L + 1)) * ↑(bsz n k BG BG' (L + 1)) := by positivity
        omega))]
  · show z.core.mem w = _
    rw [zM w (fun i' hi' => by rw [y121]; have := hnn i'; omega), yM w hw]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
theorem RD3_run (n k BG BG' Γ : ℕ) (ml : ℕ → ℕ) (fl : ℕ → ℝ) (s : MState) (h0 : s.core.ptrs 0 = n)
    (h10 : s.core.ptrs 10 = 0) (h79 : s.core.ptrs 79 = BG) (h78 : s.core.ptrs 78 = BG')
    (h101 : s.core.ptrs 101 = Γ)
    (hLT : ∀ l, 1 ≤ l → l ≤ Γ → s.intMem (s.core.ptrs 76 + l) = ml l ∧ s.core.mem (s.core.ptrs 76 + l) = fl l)
    (hST : ∀ j < Γ, s.intMem (s.core.ptrs 76 + Γ + 1 + 2 * j) = bsv k j ∧
      s.intMem (s.core.ptrs 76 + Γ + 1 + 2 * j + 1) = 2 ^ bsv k j)
    (hG : s.core.ptrs 113 = ∑ l ∈ Finset.range Γ, (ml (l + 1) * bbits n k BG BG' (l + 1) : ℕ))
    (hBB : s.core.ptrs 76 + 3 * Γ + 2 ≤ s.core.ptrs 137) :
    Runs RD3 s (fun y => ∃ sT, rd3Inv n k BG BG' ml fl (rd3Start s) Γ sT ∧ y = tick sT)
      (6 + (∑ l ∈ Finset.range Γ, (lvlCost n k BG BG' ml l + 2) + 1)) := by
  have hstr : RD3 = .seq (pcp 132 137) (.seq (pad 121 137 113) (.seq (pcp 159 121) (.seq (pad 156 76 101)
      (.seq (pin 156) (.seq (ps 122 0) (.loop 101 122 levelD)))))) := rfl
  rw [hstr]
  refine Runs.ins_pred (i := .core (.pcopy 132 137)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 121 137 113) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 159 121)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .pointerAdd 156 76 101) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pinc 156)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset 122 0)) trivial ?_ (by omega)
  have e : ains (.core (.pset 122 0)) (ains (.core (.pinc 156)) (ains (.pointerAdd 156 76 101)
    (ains (.core (.pcopy 159 121)) (ains (.pointerAdd 121 137 113) (ains (.core (.pcopy 132 137)) s))))) =
    rd3Start s := rfl
  rw [e]
  set x := rd3Start s with hx
  have xi : x.intMem = s.intMem := by simp [hx, rd3Start]
  have xm : x.core.mem = s.core.mem := by simp [hx, rd3Start]
  have xp : ∀ q, q ≠ 121 → q ≠ 122 → q ≠ 132 → q ≠ 156 → q ≠ 159 → x.core.ptrs q = s.core.ptrs q := by
    intro q a1 a2 a3 a4 a5; simp [hx, rd3Start, Function.update_apply, a1, a2, a3, a4, a5]
  have x121 : x.core.ptrs 121 = s.core.ptrs 137 + s.core.ptrs 113 := by simp [hx, rd3Start, Function.update_apply]
  have x132 : x.core.ptrs 132 = s.core.ptrs 137 := by simp [hx, rd3Start, Function.update_apply]
  have x156 : x.core.ptrs 156 = s.core.ptrs 76 + Γ + 1 := by simp [hx, rd3Start, Function.update_apply, h101]
  have x76 : x.core.ptrs 76 = s.core.ptrs 76 := xp 76 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hG0 : (0 : ℤ) ≤ s.core.ptrs 113 := by rw [hG]; positivity
  have hbits : bitBase n k BG BG' ml (x.core.ptrs 132) Γ ≤ x.core.ptrs 121 := by
    unfold bitBase; rw [x132, x121, hG]
  refine (Runs.loopV (x := 101) (y := 122) (rd3Inv n k BG BG' ml fl x) Γ (lvlCost n k BG BG' ml)
    (fun L hL y hy => ⟨?_, rd3_step n k BG BG' Γ ml fl x
      (by rw [xp 0 (by decide) (by decide) (by decide) (by decide) (by decide), h0])
      (by rw [xp 10 (by decide) (by decide) (by decide) (by decide) (by decide), h10])
      (by rw [xp 79 (by decide) (by decide) (by decide) (by decide) (by decide), h79])
      (by rw [xp 78 (by decide) (by decide) (by decide) (by decide) (by decide), h78])
      (fun l h1 h2 => by rw [xi, xm, x76]; exact hLT l h1 h2)
      (by rw [x76, x121]; omega)
      (fun j hj => by rw [xi, x156]; have := hST j hj; push_cast at this ⊢; exact this)
      (by rw [x156, x121]; omega) hbits L hL y hy⟩) (fun y hy => ?_) x ?_).mono (fun _ h => h) (by omega)
  · rw [hy.2.2.2.1 101 (by omega), xp 101 (by decide) (by decide) (by decide) (by decide) (by decide), h101,
      hy.2.2.2.2.1]
    exact_mod_cast not_le.2 hL
  · rw [hy.2.2.2.1 101 (by omega), xp 101 (by decide) (by decide) (by decide) (by decide) (by decide), h101,
      hy.2.2.2.2.1]
  · refine ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, by simp [hx, rd3Start], by simp [blkBase],
      by simp [bitBase], fun l hl => absurd hl (by omega), fun _ _ => rfl, fun _ _ => rfl⟩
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
    ∀ (n k BG BG' Γ : ℕ) (ml : ℕ → ℕ) (fl : ℕ → ℝ) (s : MState) (h0 : s.core.ptrs 0 = n)
    (h10 : s.core.ptrs 10 = 0) (h79 : s.core.ptrs 79 = BG) (h78 : s.core.ptrs 78 = BG')
    (h101 : s.core.ptrs 101 = Γ)
    (hLT : ∀ l, 1 ≤ l → l ≤ Γ → s.intMem (s.core.ptrs 76 + l) = ml l ∧ s.core.mem (s.core.ptrs 76 + l) = fl l)
    (hST : ∀ j < Γ, s.intMem (s.core.ptrs 76 + Γ + 1 + 2 * j) = bsv k j ∧
      s.intMem (s.core.ptrs 76 + Γ + 1 + 2 * j + 1) = 2 ^ bsv k j)
    (hG : s.core.ptrs 113 = ∑ l ∈ Finset.range Γ, (ml (l + 1) * bbits n k BG BG' (l + 1) : ℕ))
    (hBB : s.core.ptrs 76 + 3 * Γ + 2 ≤ s.core.ptrs 137),
    Runs RD3 s (fun y => ∃ sT, rd3Inv n k BG BG' ml fl (rd3Start s) Γ sT ∧ y = tick sT)
      (6 + (∑ l ∈ Finset.range Γ, (lvlCost n k BG BG' ml l + 2) + 1)) :=
  @LindbladStructLearn.Mach.B.RD3_run
end LindbladStructLearn.Mach.B
