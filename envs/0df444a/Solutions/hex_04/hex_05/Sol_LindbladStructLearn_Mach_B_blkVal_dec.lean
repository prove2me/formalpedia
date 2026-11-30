-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.blkVal_dec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:08.399951+00:00
-- url     : https://prove2.me/submissions/18b2b15e-9d5f-4dd0-b08d-caa56adf5736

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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
lemma pathF_front (x : Idx n k → ℂ) (D : U.Tables n k) (s0 : ℕ) (ω : ℕ → ℕ × ℕ × ℕ × ℕ) (m : ℕ)
    (σ : ℂ × Pauli n × List (Fin n)) :
    pathF x D s0 ω (m + 1) σ = pathF x D (s0 + 1) (fun i => ω (i + 1)) m (U.stepR x D s0 σ (ω 0)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pathF, ih, pathF]
    congr 1; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
lemma pathC_eq (x : Idx n k → ℂ) (D : U.Tables n k) (ℓ : ℕ) : ∀ (s0 : ℕ) (ω : Fin ℓ → ℕ × ℕ × ℕ × ℕ)
    (σ : ℂ × Pauli n × List (Fin n)), U.pathC x D s0 ℓ ω σ = pathF x D s0 (extOm ω) ℓ σ := by
  induction ℓ with
  | zero => intro s0 ω σ; rfl
  | succ ℓ ih =>
    intro s0 ω σ
    rw [U.pathC, ih, pathF_front]
    congr 1
    funext i; simp [extOm, Fin.tail]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma pref_eq (xi : ℤ → ℤ) (bp : ℤ) (v : ℕ → ℕ) (hv : ∀ i, v i ≤ 1) :
    ∀ j : ℕ, (∀ i : ℕ, i < j → xi (bp + i) = v i) → pref xi bp j = ∑ i ∈ Finset.range j, ((v i * 2 ^ i : ℕ) : ℤ) := by
  intro j
  induction j with
  | zero => intro _; simp [pref]
  | succ j ih =>
    intro hx
    simp only [pref]
    rw [ih (fun i hi => hx i (by omega)), Finset.sum_range_succ, hx j (by omega)]
    have := hv j
    rcases Nat.lt_or_ge 0 (v j) with h | h
    · rw [if_pos (by exact_mod_cast h)]
      have : v j = 1 := by omega
      simp [this]
    · rw [if_neg (by push_cast; omega)]
      have : v j = 0 := by omega
      simp [this]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma binVal_eq_sum {b : ℕ} (c : Fin b → Fin 2) (v : ℕ → ℕ) (hv : ∀ i (h : i < b), v i = c ⟨i, h⟩) :
    binVal c = ∑ i ∈ Finset.range b, v i * 2 ^ i := by
  unfold binVal
  rw [← Fin.sum_univ_eq_sum_range (fun i => v i * 2 ^ i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hv i i.isLt]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma Wst_le (k BG BG' s0 : ℕ) {a b : ℕ} (h : a ≤ b) : Wst k BG BG' s0 a ≤ Wst k BG BG' s0 b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma Wst_succ' (k BG BG' s0 m : ℕ) :
    Wst k BG BG' s0 (m + 1) = Wst k BG BG' s0 m + (bsv k (s0 + m) + 3 + BG + BG') := by
  unfold Wst; rw [Finset.sum_range_succ]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma bitsN_le {L : ℕ} (c : Fin L → Fin 2) (i : ℕ) : bitsN c i ≤ 1 := by
  unfold bitsN; split_ifs
  · have := (c ⟨i, by assumption⟩).isLt; omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma binVal_sub {L b : ℕ} (c : Fin L → Fin 2) (off : ℕ) (f : Fin b → Fin L) (hf : ∀ i, (f i : ℕ) = off + i) :
    binVal (fun i => c (f i)) = ∑ i ∈ Finset.range b, bitsN c (off + i) * 2 ^ i := by
  refine binVal_eq_sum _ _ (fun i hi => ?_)
  unfold bitsN
  have hlt : off + i < L := by have := (f ⟨i, hi⟩).isLt; rw [hf] at this; exact this
  rw [dif_pos hlt]
  congr 2; apply Fin.ext; rw [hf]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma decStep_vals (b BG BG' : ℕ) (c : Fin (b + 3 + BG + BG') → Fin 2) :
    decStep b BG BG' c = (∑ i ∈ Finset.range b, bitsN c (0 + i) * 2 ^ i, ∑ i ∈ Finset.range 3, bitsN c (b + i) * 2 ^ i,
      ∑ i ∈ Finset.range BG, bitsN c (b + 3 + i) * 2 ^ i, ∑ i ∈ Finset.range BG', bitsN c (b + 3 + BG + i) * 2 ^ i) := by
  unfold decStep
  rw [binVal_sub c 0 _ (fun i => by simp), binVal_sub c b _ (fun i => by simp),
    binVal_sub c (b + 3) _ (fun i => by simp), binVal_sub c (b + 3 + BG) _ (fun i => by simp)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma decSteps_vals (k BG BG' : ℕ) : ∀ (ℓ s0 : ℕ) (c : Fin (Wst k BG BG' s0 ℓ) → Fin 2) (m : Fin ℓ),
    decSteps k BG BG' s0 ℓ c m = stepVals k BG BG' (s0 + m) (bitsN c) (Wst k BG BG' s0 m) := by
  intro ℓ
  induction ℓ with
  | zero => intro s0 c m; exact m.elim0
  | succ ℓ ih =>
    intro s0 c m
    have hW := Wst_succ k BG BG' s0 ℓ
    refine Fin.cases ?_ (fun m' => ?_) m
    · simp only [decSteps, Fin.cons_zero, decStep_vals, stepVals, Fin.val_zero, add_zero]
      have e0 : Wst k BG BG' s0 0 = 0 := by simp [Wst]
      rw [e0]
      have hb : ∀ j, j < bsv k s0 + 3 + BG + BG' → bitsN (fun i : Fin (bsv k s0 + 3 + BG + BG') =>
          c (Fin.cast hW (Fin.castAdd (Wst k BG BG' (s0 + 1) ℓ) i))) j = bitsN c j := by
        intro j hj; unfold bitsN; rw [dif_pos hj, dif_pos (by omega)]; rfl
      simp only [zero_add]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;>
        refine Finset.sum_congr rfl (fun i hi => ?_) <;> rw [Finset.mem_range] at hi <;> rw [hb _ (by omega)]
    · simp only [decSteps, Fin.cons_succ]
      rw [ih (s0 + 1) _ m']
      have e1 : s0 + 1 + (m' : ℕ) = s0 + ((Fin.succ m' : Fin (ℓ + 1)) : ℕ) := by simp; ring
      have e2 : Wst k BG BG' s0 ((Fin.succ m' : Fin (ℓ + 1)) : ℕ) =
          bsv k s0 + 3 + BG + BG' + Wst k BG BG' (s0 + 1) m' := by
        simp only [Fin.val_succ]; exact (Wst_succ k BG BG' s0 m').symm
      rw [← e1, e2]
      have hb : ∀ j, bitsN (fun i : Fin (Wst k BG BG' (s0 + 1) ℓ) =>
          c (Fin.cast hW (Fin.natAdd (bsv k s0 + 3 + BG + BG') i))) j =
          bitsN c (bsv k s0 + 3 + BG + BG' + j) := by
        intro j; unfold bitsN
        by_cases hj : j < Wst k BG BG' (s0 + 1) ℓ
        · rw [dif_pos hj, dif_pos (by omega)]; rfl
        · rw [dif_neg hj, dif_neg (by omega)]
      simp only [stepVals, hb]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;>
        refine Finset.sum_congr rfl (fun i _ => ?_) <;> congr 2 <;> ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n k : ℕ}
lemma pathF_congr (x : Idx n k → ℂ) (D : U.Tables n k) (s0 : ℕ) (ω ω' : ℕ → ℕ × ℕ × ℕ × ℕ) :
    ∀ ℓ, (∀ m < ℓ, ω m = ω' m) → ∀ σ, pathF x D s0 ω ℓ σ = pathF x D s0 ω' ℓ σ := by
  intro ℓ
  induction ℓ with
  | zero => intro _ σ; rfl
  | succ ℓ ih => intro h σ; simp only [pathF]; rw [ih (fun m hm => h m (by omega)), h ℓ (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n k : ℕ}
lemma omDec_vals (xi : ℤ → ℤ) (bp : ℤ) (k BG BG' s : ℕ) (v : ℕ → ℕ) (hv : ∀ i, v i ≤ 1) (off : ℕ)
    (hx : ∀ i : ℕ, i < bsv k s + 3 + BG + BG' → xi (bp + i) = v (off + i)) :
    omDec xi bp (bsv k s) BG BG' = stepVals k BG BG' s v off := by
  have hp : ∀ (q : ℕ) (j : ℕ), q + j ≤ bsv k s + 3 + BG + BG' →
      (pref xi (bp + q) j).toNat = ∑ i ∈ Finset.range j, v (off + q + i) * 2 ^ i := by
    intro q j hqj
    rw [pref_eq xi (bp + q) (fun i => v (off + q + i)) (fun i => hv _) j (fun i hi => by
      rw [show bp + (q : ℤ) + (i : ℤ) = bp + ((q + i : ℕ) : ℤ) by push_cast; ring, hx (q + i) (by omega)]
      congr 1; ring)]
    rw [← Nat.cast_sum, Int.toNat_natCast]
  unfold omDec stepVals
  have h0 := hp 0 (bsv k s) (by omega)
  have h1 := hp (bsv k s) 3 (by omega)
  have h2 := hp (bsv k s + 3) BG (by omega)
  have h3 := hp (bsv k s + 3 + BG) BG' (by omega)
  simp only [Nat.cast_zero, add_zero] at h0
  push_cast at h1 h2 h3
  rw [show bp + (bsv k s : ℤ) + 3 = bp + ((bsv k s : ℤ) + 3) by ring,
    show bp + ((bsv k s : ℤ) + 3) + BG = bp + ((bsv k s : ℤ) + 3 + BG) by ring]
  rw [h0, h1, h2, h3]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;>
    refine Finset.sum_congr rfl (fun i _ => ?_) <;> congr 2 <;> ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n k : ℕ}
lemma bitOff_eq_Wst (k BG BG' m : ℕ) : bitOff k BG BG' m = Wst k BG BG' 0 m := by
  unfold bitOff Wst; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n k : ℕ}
lemma rhoOf_dec (xi : ℤ → ℤ) (bo : ℤ) (L : ℕ) (c : Fin (2 * n + L) → Fin 2)
    (hxi : ∀ i : ℕ, i < 2 * n + L → xi (bo + i) = bitsN c i) :
    rhoOf n xi bo = decRho n (fun i => c (Fin.castAdd L i)) := by
  funext j
  apply Fin.ext
  simp only [rhoOf, decRho]
  have hj := j.isLt
  have e1 := hxi (2 * j) (by omega); push_cast at e1
  have e2 := hxi (2 * j + 1) (by omega); push_cast at e2
  rw [show bo + 2 * ((j : ℕ) : ℤ) + 1 = bo + (2 * ((j : ℕ) : ℤ) + 1) by ring, e1, e2]
  unfold bitsN
  rw [dif_pos (by omega), dif_pos (by omega)]
  rw [show (2 : ℤ) * (((c ⟨2 * (j : ℕ), by omega⟩ : Fin 2) : ℕ) : ℤ) + (((c ⟨2 * (j : ℕ) + 1, by omega⟩ : Fin 2) : ℕ) : ℤ) =
    ((2 * (c ⟨2 * (j : ℕ), by omega⟩ : ℕ) + (c ⟨2 * (j : ℕ) + 1, by omega⟩ : ℕ) : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]
  rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n k : ℕ}
lemma omBlk_dec (k BG BG' : ℕ) (ℓ : ℕ) (xi : ℤ → ℤ) (bo : ℤ) (c : Fin (2 * n + Wst k BG BG' 0 ℓ) → Fin 2)
    (hxi : ∀ i : ℕ, i < 2 * n + Wst k BG BG' 0 ℓ → xi (bo + i) = bitsN c i) (m : ℕ) (hm : m < ℓ) :
    omBlk k BG BG' xi (bo + 2 * n) m =
      decSteps k BG BG' 0 ℓ (fun i => c (Fin.natAdd (2 * n) i)) ⟨m, hm⟩ := by
  rw [decSteps_vals]
  unfold omBlk
  simp only [zero_add]
  have hW := Wst_le k BG BG' 0 (show m + 1 ≤ ℓ from hm)
  rw [Wst_succ'] at hW
  simp only [zero_add] at hW
  refine omDec_vals xi _ k BG BG' m _ (bitsN_le _) _ (fun i hi => ?_)
  rw [bitOff_eq_Wst, show bo + 2 * (n : ℤ) + ((Wst k BG BG' 0 m : ℕ) : ℤ) + (i : ℤ) =
    bo + ((2 * n + (Wst k BG BG' 0 m + i) : ℕ) : ℤ) by push_cast; ring, hxi _ (by omega)]
  unfold bitsN
  rw [dif_pos (by omega), dif_pos (by omega)]
  rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n k : ℕ}
lemma blkVal_dec (x : Idx n k → ℂ) (D : U.Tables n k) (BG BG' : ℕ) (P : Pauli n × Pauli n) (ℓ : ℕ) (f : ℝ)
    (xi : ℤ → ℤ) (bo : ℤ) (c : Fin (2 * n + Wst k BG BG' 0 ℓ) → Fin 2)
    (hxi : ∀ i : ℕ, i < 2 * n + Wst k BG BG' 0 ℓ → xi (bo + i) = bitsN c i) :
    blkVal x D BG BG' xi P ℓ f (rhoOf n xi bo) (bo + 2 * n) =
      (f : ℂ) * blkCore x D P ℓ (decRho n (fun i => c (Fin.castAdd _ i)))
        (decSteps k BG BG' 0 ℓ (fun i => c (Fin.natAdd (2 * n) i))) := by
  unfold blkVal blkCore
  rw [rhoOf_dec xi bo _ c hxi, pathC_eq x D ℓ 0]
  rw [pathF_congr x D 0 (omBlk k BG BG' xi (bo + 2 * n)) (extOm (decSteps k BG BG' 0 ℓ
    (fun i => c (Fin.natAdd (2 * n) i)))) ℓ (fun m hm => by
      rw [omBlk_dec k BG BG' ℓ xi bo c hxi m hm]; simp [extOm, hm])]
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
    ∀ {n : ℕ} {k : ℕ} (x : Idx n k → ℂ) (D : U.Tables n k) (BG BG' : ℕ) (P : Pauli n × Pauli n) (ℓ : ℕ) (f : ℝ)
    (xi : ℤ → ℤ) (bo : ℤ) (c : Fin (2 * n + Wst k BG BG' 0 ℓ) → Fin 2)
    (hxi : ∀ i : ℕ, i < 2 * n + Wst k BG BG' 0 ℓ → xi (bo + i) = bitsN c i),
    blkVal x D BG BG' xi P ℓ f (rhoOf n xi bo) (bo + 2 * n) =
      (f : ℂ) * blkCore x D P ℓ (decRho n (fun i => c (Fin.castAdd _ i)))
        (decSteps k BG BG' 0 ℓ (fun i => c (Fin.natAdd (2 * n) i))) :=
  @LindbladStructLearn.Mach.B.blkVal_dec
end LindbladStructLearn.Mach.B
