-- Prove2me | solution 1 for LindbladStructLearn.Supplement.theorem_5_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:43:43.035245+00:00
-- url     : https://prove2.me/submissions/6093bb9c-c5d0-45dd-a57f-738230fb08a9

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
import Theorems.hex_9c.hex_eb.Thm_LindbladStructLearn_Mach_B_cost13
import Theorems.hex_a7.hex_6b.Thm_LindbladStructLearn_Mach_B_prob_main13
import Theorems.hex_b4.hex_0f.Thm_LindbladStructLearn_Mach_B_reach_main13
import Theorems.hex_5c.hex_56.Thm_LindbladStructLearn_CPT_evolution_isChannel
import Theorems.hex_51.hex_94.Thm_LindbladStructLearn_Mach_B_dur_bound
import Theorems.hex_a0.hex_cd.Thm_LindbladStructLearn_Mach_B_admissible_prog55

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma mass_zero (s : MState) (E : MState → Prop) [DecidablePred E] :
    mass P n evo 0 s E = if E s then 1 else 0 := by
  simp only [mass]; congr
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma mass_succ (N : ℕ) (s : MState) (E : MState → Prop) :
    mass P n evo (N + 1) s E = ((branches P n evo s).map fun b => b.1 * mass P n evo N b.2 E).sum :=
  rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_succ (N : ℕ) (s s' : MState) :
    Reach P n evo (N + 1) s s' ↔ ∃ b ∈ branches P n evo s, b.1 ≠ 0 ∧ Reach P n evo N b.2 s' :=
  Iff.rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
/-- a deterministic step: a single branch of weight one -/
lemma mass_det {s s' : MState} (h : branches P n evo s = [(1, s')]) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 1) s E = mass P n evo N s' E := by
  rw [mass_succ, h]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_det {s s' : MState} (h : branches P n evo s = [(1, s')]) (N : ℕ) (x : MState) :
    Reach P n evo (N + 1) s x ↔ Reach P n evo N s' x := by
  rw [reach_succ, h]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_halted {s : MState} (h : Halted s) : branches P n evo s = [(1, s)] := by
  unfold branches Halted at *
  simp [h]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma mass_halted {s : MState} (h : Halted s) (N : ℕ) (E : MState → Prop) [DecidablePred E] :
    mass P n evo N s E = if E s then 1 else 0 := by
  induction N with
  | zero => exact mass_zero s E
  | succ N ih => rw [mass_det (branches_halted h), ih]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_halted {s : MState} (h : Halted s) (N : ℕ) (x : MState) :
    Reach P n evo N s x ↔ x = s := by
  induction N with
  | zero => exact Iff.rfl
  | succ N ih => rw [reach_det (branches_halted h), ih]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
/-- iterate deterministic steps -/
lemma mass_det_run (f : MState → MState) (m : ℕ) (s : MState)
    (h : ∀ i < m, branches P n evo (f^[i] s) = [(1, f^[i+1] s)]) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + m) s E = mass P n evo N (f^[m] s) E := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    rw [show N + (m + 1) = (N + 1) + m by ring, ih (fun i hi => h i (by omega)) (N + 1)]
    exact mass_det (h m (by omega)) N E
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_det_run (f : MState → MState) (m : ℕ) (s : MState)
    (h : ∀ i < m, branches P n evo (f^[i] s) = [(1, f^[i+1] s)]) (N : ℕ) (x : MState) :
    Reach P n evo (N + m) s x ↔ Reach P n evo N (f^[m] s) x := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    rw [show N + (m + 1) = (N + 1) + m by ring, ih (fun i hi => h i (by omega)) (N + 1)]
    exact reach_det (h m (by omega)) N x
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_det (P : Program) (s : MState) (ins : Instr) (hpc : P[s.core.pc]? = some ins)
    (hdet : IsDet ins) (hout : s.output = none) :
    branches P n evo s = [(1, dstep P s)] := by
  unfold branches dstep
  simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]
  rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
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
lemma DetRun.mass {m : ℕ} {s s' : MState} (h : DetRun P m s s') (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + m) s E = mass P n evo N s' E := by
  rw [← h.2]
  apply mass_det_run (dstep P) m s
  intro i hi
  obtain ⟨hout, ins, hpc, hdet⟩ := h.1 i hi
  rw [Function.iterate_succ_apply']
  exact branches_det P _ ins hpc hdet hout
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.reach {m : ℕ} {s s' : MState} (h : DetRun P m s s') (N : ℕ) (x : MState) :
    Reach P n evo (N + m) s x ↔ Reach P n evo N s' x := by
  rw [← h.2]
  apply reach_det_run (dstep P) m s
  intro i hi
  obtain ⟨hout, ins, hpc, hdet⟩ := h.1 i hi
  rw [Function.iterate_succ_apply']
  exact branches_det P _ ins hpc hdet hout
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
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_halt {s : MState} {a : ℕ} (h : P[s.core.pc]? = some (.halt a)) (hout : s.output = none) :
    branches P n evo s = [(1, haltSt s a)] := by
  unfold branches; simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]; rw [h]
  simp only [haltSt]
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
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S0_len (k : ℕ) : (S0 k).len = 71 := by
  simp [S0, seqs, tableEntries, Stmt.len, iload, pset, padd, istore, rconst, preal, rdiv]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S2_len (k : ℕ) : (S2 k).len = 95 := by
  simp [S2, body2, copyBody, validBody, within, beyond, inval, odoBody, seqs, Stmt.len, iload, pset,
    padd, istore, pinc, pdec, pcopy, skip]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S3_len (k : ℕ) : (S3 k).len = 106 := by
  simp [S3, body3, core3, sampBody, siteBody, caseE, seqs, Stmt.len, iload, pset, padd, psub, istore, pinc,
    rconst, rmul, radd, rsub, rstore, skip]
end LindbladStructLearn.Mach.A1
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
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma sum_tens (F : Fin n → Bool → Op Bool) :
    ∑ w : Qubits n, tens (fun i => F i (w i)) = tens (fun i => ∑ b, F i b) := by
  ext x y
  simp only [tens, Matrix.sum_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma eigenProj_eq (A : Pauli n) (v : Qubits n) :
    eigenProj A v = tens (fun i => oneEigenProj (A i) (v i)) := rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma one_eigen_sum (a : Fin 4) :
    ∑ b : Bool, oneEigenProj a b = 1 := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;>
    simp [oneEigenProj, onePauli, Fintype.sum_bool] <;> norm_num
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_conjTranspose (P : Pauli n) : (pauliMatrix P)ᴴ = pauliMatrix P := by
  rw [pauliMatrix_eq_tens, tens_conjTranspose]
  simp_rw [onePauli_conjTranspose]
end LindbladStructLearn.AAux
namespace LindbladStructLearn
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn.FourierAux LindbladStructLearn.AAux
variable {n : ℕ}
lemma oneEigenProj_trace (a : Fin 4) (b : Bool) : (oneEigenProj a b).trace = 1 := by
  fin_cases a <;> cases b <;>
    simp [oneEigenProj, onePauli, Matrix.trace] <;> norm_num
end LindbladStructLearn
namespace LindbladStructLearn
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn.FourierAux LindbladStructLearn.AAux
variable {n : ℕ}
lemma eigenProj_trace (A : Pauli n) (v : Qubits n) : (eigenProj A v).trace = 1 := by
  rw [eigenProj_eq, tens_trace]
  simp [oneEigenProj_trace]
end LindbladStructLearn
namespace LindbladStructLearn
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn.FourierAux LindbladStructLearn.AAux
variable {n : ℕ}
lemma eigenProj_sum (B : Pauli n) : ∑ w : Qubits n, eigenProj B w = 1 := by
  simp_rw [eigenProj_eq]
  rw [sum_tens (fun i b => oneEigenProj (B i) b)]
  simp_rw [one_eigen_sum]
  ext x y
  simp only [tens, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
end LindbladStructLearn
namespace LindbladStructLearn
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn.FourierAux LindbladStructLearn.AAux
variable {n : ℕ}
theorem bornAmp_sum (Φ : Super (Qubits n) (Qubits n)) (hΦ : IsChannel Φ) (A : Pauli n)
    (v : Qubits n) (B : Pauli n) : ∑ w : Qubits n, bornAmp Φ A v B w = 1 := by
  simp only [bornAmp]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, eigenProj_sum, Matrix.one_mul, hΦ.2,
    eigenProj_trace]
end LindbladStructLearn
namespace LindbladStructLearn
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn.FourierAux LindbladStructLearn.AAux
variable {n : ℕ}
lemma bornAmp_re_sum (Φ : Super (Qubits n) (Qubits n)) (hΦ : IsChannel Φ) (A : Pauli n)
    (v : Qubits n) (B : Pauli n) : ∑ w : Qubits n, (bornAmp Φ A v B w).re = 1 := by
  rw [← Complex.re_sum, bornAmp_sum Φ hΦ, Complex.one_re]
end LindbladStructLearn
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_add (b : ℕ) : ∀ (a : ℕ) (s x : MState),
    Reach P n evo (a + b) s x ↔ ∃ y, Reach P n evo a s y ∧ Reach P n evo b y x := by
  intro a
  induction a with
  | zero => intro s x; simp only [zero_add, Reach]; exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨y, hy, h⟩ => hy ▸ h⟩
  | succ a ih =>
    intro s x
    rw [show a + 1 + b = (a + b) + 1 by ring, reach_succ]
    constructor
    · rintro ⟨br, hbr, h0, hr⟩
      obtain ⟨y, h1, h2⟩ := (ih br.2 x).mp hr
      exact ⟨y, by rw [reach_succ]; exact ⟨br, hbr, h0, h1⟩, h2⟩
    · rintro ⟨y, h1, h2⟩
      rw [reach_succ] at h1
      obtain ⟨br, hbr, h0, hr⟩ := h1
      exact ⟨br, hbr, h0, (ih br.2 x).mpr ⟨y, hr, h2⟩⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.adm_comp (st : Stmt) (h : st.Adm) : ∀ base, ∀ op ∈ st.comp base, AdmI op := by
  induction st with
  | ins i => intro base op hop; simp [Stmt.comp] at hop; subst hop; exact h
  | seq a b iha ihb =>
    intro base op hop; simp only [Stmt.comp, List.mem_append] at hop
    rcases hop with hop | hop
    · exact iha h.1 _ op hop
    · exact ihb h.2 _ op hop
  | loop x y b ih =>
    intro base op hop; simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with (hop | hop) | hop
    · subst hop; trivial
    · exact ih h _ op hop
    · subst hop; trivial
  | ite x y a b iha ihb =>
    intro base op hop; simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with ((hop | hop) | hop) | hop
    · subst hop; trivial
    · exact ihb h.2 _ op hop
    · subst hop; trivial
    · exact iha h.1 _ op hop
end LindbladStructLearn.Mach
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog_length (k : ℕ) : (A1.prog k).length = 298 := by
  simp [A1.prog, Stmt.comp_length, A1.S0_len, A1.S2_len, A1.S3_len, A1.S1, A1.a1, A1.a2, A1.a3]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma len_A (k : ℕ) (ins : Instr) : (((A1.prog k).take 297).set 0 ins).length = 297 := by
  rw [List.length_set, List.length_take, prog_length]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma roundCode_length (k : ℕ) : (roundCode k).length = (RPre k).len + 6 + RPostX.len + 1 := by
  simp [roundCode, Stmt2.comp_length, coinCode]; omega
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
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_mul (a b c d : Op I) : leftRight a b * leftRight c d = leftRight (a * c) (d * b) := by
  funext ij rs
  simp only [leftRight, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  ring
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_add_left (a a' b : Op I) : leftRight (a + a') b = leftRight a b + leftRight a' b := by
  funext ij rs; simp [leftRight, add_mul]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_add_right (a b b' : Op I) : leftRight a (b + b') = leftRight a b + leftRight a b' := by
  funext ij rs; simp [leftRight, mul_add]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_smul_left (c : ℂ) (a b : Op I) : leftRight (c • a) b = c • leftRight a b := by
  funext ij rs; simp [leftRight, mul_assoc]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_smul_right (c : ℂ) (a b : Op I) : leftRight a (c • b) = c • leftRight a b := by
  funext ij rs; simp [leftRight]; ring
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_one_one : leftRight (1 : Op I) 1 = 1 := by
  funext ij rs
  simp only [leftRight, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : ij.1 = rs.1 <;> by_cases h2 : rs.2 = ij.2 <;> simp [h1, h2] <;> exact fun h => h2 h.symm
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_left_pow (a : Op I) (m : ℕ) : leftRight a 1 ^ m = leftRight (a ^ m) 1 := by
  induction m with
  | zero => simp [leftRight_one_one]
  | succ m ih => rw [pow_succ, ih, leftRight_mul, pow_succ, one_mul]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma leftRight_right_pow (b : Op I) (m : ℕ) : leftRight 1 b ^ m = leftRight 1 (b ^ m) := by
  induction m with
  | zero => simp [leftRight_one_one]
  | succ m ih => rw [pow_succ, ih, leftRight_mul, mul_one, pow_succ']
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
/-- an exponential is preserved by a continuous linear map that preserves powers -/
lemma exp_map_of_pow {A B : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (f : A →L[ℂ] B) (hpow : ∀ (x : A) (m : ℕ), f (x ^ m) = (f x) ^ m) (x : A) :
    f (NormedSpace.exp x) = NormedSpace.exp (f x) := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).mapL f
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (f x)
  simp only [map_smul, hpow] at h1
  exact h1.unique h2
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing Matrix
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
lemma exp_drift_aux (G : Op I) (s : ℝ) :
    NormedSpace.exp (leftRight ((s : ℂ) • G) 1) = leftRight (NormedSpace.exp ((s : ℂ) • G)) 1 ∧
    NormedSpace.exp (leftRight 1 ((s : ℂ) • Gᴴ)) = leftRight 1 (NormedSpace.exp ((s : ℂ) • Gᴴ)) := by
  let _ : NormedRing (Op I) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Op I) := Matrix.linftyOpNormedAlgebra
  let _ : NormedRing (Super I I) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Super I I) := Matrix.linftyOpNormedAlgebra
  let φ : Op I →L[ℂ] Super I I :=
    ⟨{ toFun := fun a => leftRight a 1
       map_add' := fun a b => leftRight_add_left a b 1
       map_smul' := fun c a => leftRight_smul_left c a 1 }, by
      show Continuous fun a : Op I => leftRight a 1
      unfold leftRight; fun_prop⟩
  let ψ : Op I →L[ℂ] Super I I :=
    ⟨{ toFun := fun b => leftRight 1 b
       map_add' := fun a b => leftRight_add_right 1 a b
       map_smul' := fun c a => leftRight_smul_right c 1 a }, by
      show Continuous fun b : Op I => leftRight 1 b
      unfold leftRight; fun_prop⟩
  have hφ : ∀ (x : Op I) (m : ℕ), φ (x ^ m) = (φ x) ^ m := fun x m => (leftRight_left_pow x m).symm
  have hψ : ∀ (x : Op I) (m : ℕ), ψ (x ^ m) = (ψ x) ^ m := fun x m => (leftRight_right_pow x m).symm
  have e1 := (exp_map_of_pow φ hφ ((s : ℂ) • G)).symm
  have e2 := (exp_map_of_pow ψ hψ ((s : ℂ) • Gᴴ)).symm
  constructor
  · exact e1
  · exact e2
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix MatrixOrder
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
lemma leftRight_sum_left {ι : Type} (s : Finset ι) (f : ι → Op (Qubits n)) (b : Op (Qubits n)) :
    leftRight (∑ i ∈ s, f i) b = ∑ i ∈ s, leftRight (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => funext ij rs; simp [leftRight]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, leftRight_add_left, ih]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix MatrixOrder
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
lemma leftRight_sum_right {ι : Type} (s : Finset ι) (a : Op (Qubits n)) (f : ι → Op (Qubits n)) :
    leftRight a (∑ i ∈ s, f i) = ∑ i ∈ s, leftRight a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext ij rs; simp [leftRight]
  | insert c s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, leftRight_add_right, ih]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix MatrixOrder
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
lemma conjTranspose_sum {ι : Type} (s : Finset ι) (f : ι → Op (Qubits n)) :
    (∑ i ∈ s, f i)ᴴ = ∑ i ∈ s, (f i)ᴴ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, conjTranspose_add, ih]
end LindbladStructLearn.CPT
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma prm_teta (k n T : ℕ) (t η δ : ℝ) : (prmOf k n T t η δ).teta = t * η := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma Stmt2.adm_comp (st : Stmt2) (h : Stmt2.Adm st) : ∀ base, ∀ op ∈ st.comp base, AdmI op := by
  induction st with
  | ins i => intro base op hop; simp [Stmt2.comp] at hop; subst hop; exact h
  | seq a b iha ihb =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append] at hop
    rcases hop with hop | hop
    · exact iha h.1 _ op hop
    · exact ihb h.2 _ op hop
  | loop x y b ih =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with (hop | hop) | hop
    · subst hop; trivial
    · exact ih h _ op hop
    · subst hop; trivial
  | ite x y a b iha ihb =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with ((hop | hop) | hop) | hop
    · subst hop; trivial
    · exact ihb h.2 _ op hop
    · subst hop; trivial
    · exact iha h.1 _ op hop
  | iteR r a b iha ihb =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with ((hop | hop) | hop) | hop
    · subst hop; trivial
    · exact ihb h.2 _ op hop
    · subst hop; trivial
    · exact iha h.1 _ op hop
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_ofNat (m : ℕ) [m.AtLeastTwo] : ∃ q : ℚ, (OfNat.ofNat m : ℝ) = (q : ℝ) := ⟨OfNat.ofNat m, by simp⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_zero : ∃ q : ℚ, (0 : ℝ) = (q : ℝ) := ⟨0, by simp⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_one : ∃ q : ℚ, (1 : ℝ) = (q : ℝ) := ⟨1, by simp⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_div {a b : ℝ} (ha : ∃ q : ℚ, a = q) (hb : ∃ q : ℚ, b = q) : ∃ q : ℚ, a / b = q := by
  obtain ⟨p, rfl⟩ := ha; obtain ⟨q, rfl⟩ := hb; exact ⟨p / q, by push_cast; rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_neg {a : ℝ} (ha : ∃ q : ℚ, a = q) : ∃ q : ℚ, -a = q := by
  obtain ⟨p, rfl⟩ := ha; exact ⟨-p, by push_cast; rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_inv {a : ℝ} (ha : ∃ q : ℚ, a = q) : ∃ q : ℚ, a⁻¹ = q := by
  obtain ⟨p, rfl⟩ := ha; exact ⟨p⁻¹, by push_cast; rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog13_eq (k : ℕ) : prog13 k = M13 k ++ tail13 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma len55 (k : ℕ) : (prog55 k).length = aPRE k + (PRE k).len + 1 := by
  simp only [prog55, List.length_append, len_A, Stmt2.comp_length, roundCode_length, List.length_singleton,
    aPRE, aJ, aPost, aCoin, aR, aH]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma M13_len (k : ℕ) : (M13 k).length = aT13 k := by simp [M13, aT13]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aH_lt_aJ (k : ℕ) : aH < aJ k := by unfold aJ aPost aCoin aR; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aJ_lt_aT (k : ℕ) : aJ k < aT13 k := by rw [aT13, len55]; unfold aPRE; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aH_gt (k : ℕ) : 297 < aH := by
  unfold aH; have : 0 < COPY.len := by simp [COPY, sq, Stmt2.len]
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog13_get_mod (k : ℕ) :
    (prog13 k)[0]? = some (.core (.pjle 0 0 (aT13 k))) ∧
    (prog13 k)[aH]? = some (.core (.pjle 0 0 (aI13 k))) ∧
    (prog13 k)[aJ k]? = some (.core (.pjle 0 0 (aU13 k))) := by
  have hl : (prog55 k).length = aT13 k := rfl
  have h1 : 0 < aT13 k := by have := aJ_lt_aT k; omega
  have h2 := aJ_lt_aT k
  have h3 := aH_lt_aJ k
  refine ⟨?_, ?_, ?_⟩
  · rw [prog13_eq, List.getElem?_append_left (by rw [M13_len]; exact h1)]
    unfold M13
    rw [List.getElem?_set_ne (by have := aH_gt k; omega), List.getElem?_set_ne (by have := aH_gt k; omega),
      List.getElem?_set_self (by rw [hl]; exact h1)]
  · rw [prog13_eq, List.getElem?_append_left (by rw [M13_len]; omega)]
    unfold M13
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hl]; omega)]
  · rw [prog13_eq, List.getElem?_append_left (by rw [M13_len]; omega)]
    unfold M13
    rw [List.getElem?_set_self (by simp [hl]; omega)]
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
lemma pl_PRE13a (k : ℕ) : Placed (prog13 k) (aT13 k) (PRE13a.comp (aT13 k)) := by
  have := tail_placed k [] (s1 k) (s2 k ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ s9 k)
    (by simp only [tail13_eq, List.append_assoc, List.nil_append])
  simpa [s1] using this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_jle1 (k : ℕ) : (prog13 k)[aT13 k + PRE13a.len]? = some (.core (.jle 303 (aZ13 k))) := by
  have := tail_get k (s1 k) ([.core (.jle 304 (aZ13 k))] ++ s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ s9 k)
    (.core (.jle 303 (aZ13 k))) (by simp only [tail13_eq, s2, List.append_assoc]; rfl)
  rwa [l1] at this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_jle2 (k : ℕ) : (prog13 k)[aT13 k + PRE13a.len + 1]? = some (.core (.jle 304 (aZ13 k))) := by
  have := tail_get k (s1 k ++ [.core (.jle 303 (aZ13 k))]) (s3 k ++ s4 k ++ s5 ++ s6 k ++ s7 ++ s8 k ++ s9 k)
    (.core (.jle 304 (aZ13 k))) (by simp only [tail13_eq, s2, List.append_assoc]; rfl)
  rw [List.length_append, l1] at this; simpa [add_assoc] using this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_Z (k : ℕ) : (prog13 k)[aZ13 k]? = some (.core (.pset 305 2)) ∧
    (prog13 k)[aZ13 k + 1]? = some (.halt 305) := by
  constructor
  · have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k) ([.halt 305] ++ s6 k ++ s7 ++ s8 k ++ s9 k)
      (.core (.pset 305 2)) (by simp only [tail13_eq, s5, List.append_assoc]; rfl)
    simp only [List.length_append, l1, l3] at this; simpa [add_assoc, s2, s4, aZ13] using this
  · have := tail_get k (s1 k ++ s2 k ++ s3 k ++ s4 k ++ [.core (.pset 305 2)]) (s6 k ++ s7 ++ s8 k ++ s9 k)
      (.halt 305) (by simp only [tail13_eq, s5, List.append_assoc]; rfl)
    simp only [List.length_append, l1, l3] at this; simpa [add_assoc, s2, s4, aZ13] using this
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
lemma jle_det_t {P : Program} {t : MState} {a r tg : ℕ} (hf : P[a]? = some (.core (.jle r tg)))
    (hc : t.core.regs r ≤ 0) (hout : t.output = none) :
    DetRun P 1 (setpc t a) (setpc (tick t) tg) := by
  have hf' : P[(setpc t a).core.pc]? = some (.core (.jle r tg)) := by simpa using hf
  have h := DetRun.single hf' trivial (by simpa using hout)
  rwa [jle_t' hf' hc] at h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma jle_det_f {P : Program} {t : MState} {a r tg : ℕ} (hf : P[a]? = some (.core (.jle r tg)))
    (hc : ¬ t.core.regs r ≤ 0) (hout : t.output = none) :
    DetRun P 1 (setpc t a) (setpc (tick t) (a + 1)) := by
  have hf' : P[(setpc t a).core.pc]? = some (.core (.jle r tg)) := by simpa using hf
  have h := DetRun.single hf' trivial (by simpa using hout)
  rwa [jle_f' hf' hc] at h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma plain_det {P : Program} {t : MState} {a : ℕ} {i : Instr} (hf : P[a]? = some i) (hp : Plain i)
    (hout : t.output = none) :
    DetRun P 1 (setpc t a) (setpc (ains i (setpc t a)) (a + 1)) := by
  have hf' : P[(setpc t a).core.pc]? = some i := by simpa using hf
  have h := DetRun.single hf' (Plain.isDet hp) (by simpa using hout)
  rwa [dstep_plain hf' hp] at h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma PRE13a_wf : PRE13a.WF := by simp [PRE13a, sq, Stmt2.WF, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma s13_work (n : ℕ) (g ε δ : ℝ) : (s13 n g ε δ).work = 0 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma s13_int (n : ℕ) (g ε δ : ℝ) : (s13 n g ε δ).intMem = fun z => if z = 0 then (n : ℤ) else 0 := by
  funext z
  simp only [s13, listInput, initState]
  by_cases h0 : z = 0
  · subst h0; simp
  · by_cases hz : 0 ≤ z
    · rw [if_pos hz, if_neg h0]
      have : 1 ≤ z.toNat := by omega
      simp [List.getD, List.getElem?_eq_none (show [(n : ℤ)].length ≤ z.toNat by simp; omega)]
    · rw [if_neg hz, if_neg h0]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
/-- the state after `PRE13a` -/
lemma PRE13a_fin (y : MState) :
    let u := PRE13a.fin y
    u.core.regs 300 = y.core.mem 0 ∧ u.core.regs 301 = y.core.mem 1 ∧ u.core.regs 302 = 1 ∧
    u.core.regs 303 = y.core.mem 0 - y.core.mem 1 ∧ u.core.regs 304 = 1 - y.core.mem 1 ∧
    u.core.ptrs 10 = y.core.ptrs 10 ∧ u.core.mem = y.core.mem ∧ u.intMem = y.intMem ∧
    u.output = y.output ∧ u.durations = y.durations ∧ PRE13a.steps y = 7 := by
  simp only [PRE13a, sq, Stmt2.fin, Stmt2.steps, ps, rld, pin, rcn, rsu, ains_pset, ains_load, ains_pinc,
    ains_const, ains_sub, tick_eq, Function.update_apply]
  simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma PRE13a_noLoop : PRE13a.NoLoop := by simp [PRE13a, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
/-- zero branch -/
theorem start_zero (k n : ℕ) (g ε δ : ℝ) (hz : g ≤ ε ∨ 1 ≤ ε) :
    ∃ m z, DetRun (prog13 k) m (s13 n g ε δ) z ∧ m ≤ 11 ∧ z.core.pc = aZ13 k + 1 ∧ z.output = none ∧
      z.core.ptrs 305 = 2 ∧ z.intMem = (s13 n g ε δ).intMem ∧ z.durations = [] := by
  set s0 := s13 n g ε δ
  have e0 : setpc s0 0 = s0 := rfl
  have d0 := pj_det (P := prog13 k) (t := s0) (prog13_get_mod k).1 le_rfl rfl
  rw [e0] at d0
  set y := tick s0
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := PRE13a_fin y
  have d1 := (PRE13a.exec_fin PRE13a_noLoop y).detRun (P := prog13 k) (aT13 k) (pl_PRE13a k) PRE13a_wf rfl
  set y1 := PRE13a.fin y
  have y1o : y1.output = none := by rw [a9]; rfl
  rcases le_or_gt g ε with hge | hlt
  · have d2 := jle_det_t (P := prog13 k) (t := y1) (pl_jle1 k) (by rw [a4]; show g - ε ≤ 0; linarith) y1o
    have d3 := plain_det (P := prog13 k) (t := tick y1) (pl_Z k).1 trivial y1o
    refine ⟨_, _, ((d0.trans d1).trans d2).trans d3, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · rw [a11]; norm_num
    · simp [ains_pset]
    · simp [ains_pset, setpc, a8, y]
    · simp [ains_pset, setpc, a10, y]; rfl
  · have h1 : 1 ≤ ε := by rcases hz with h | h; · linarith
                          · exact h
    have d2 := jle_det_f (P := prog13 k) (t := y1) (pl_jle1 k) (by rw [a4]; show ¬ g - ε ≤ 0; linarith) y1o
    have c5 : (tick y1).core.regs 304 ≤ 0 := by
      show y1.core.regs 304 ≤ 0; rw [a5]; show 1 - ε ≤ 0; linarith
    have d2' := jle_det_t (P := prog13 k) (t := tick y1) (pl_jle2 k) c5 y1o
    have d3 := plain_det (P := prog13 k) (t := tick (tick y1)) (pl_Z k).1 trivial y1o
    refine ⟨_, _, (((d0.trans d1).trans d2).trans d2').trans d3, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · rw [a11]
    · simp [ains_pset]
    · simp [ains_pset, setpc, a8, y]
    · simp [ains_pset, setpc, a10, y]; rfl
end LindbladStructLearn.Mach.B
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
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma hamOp_eq (x : HIdx n k → ℂ) : hamOp x = Complex.I • hamA x := rfl
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma exp_adS (x : HIdx n k → ℂ) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • adS x) =
      leftRight (NormedSpace.exp ((t : ℂ) • hamA x)) (NormedSpace.exp ((t : ℂ) • (-hamA x))) := by
  have hc : Commute (leftRight ((t : ℂ) • hamA x) 1) (leftRight 1 ((t : ℂ) • (-hamA x))) := by
    show leftRight _ 1 * leftRight 1 _ = leftRight 1 _ * leftRight _ 1
    rw [leftRight_mul, leftRight_mul, mul_one, one_mul, mul_one, one_mul]
  have e0 : (t : ℂ) • adS x = leftRight ((t : ℂ) • hamA x) 1 + leftRight 1 ((t : ℂ) • (-hamA x)) := by
    unfold adS; rw [smul_add, leftRight_smul_left, leftRight_smul_right]
  rw [e0, Matrix.exp_add_of_commute _ _ hc]
  obtain ⟨e1, -⟩ := exp_drift_aux (hamA x) t
  obtain ⟨-, e2⟩ := exp_drift_aux ((-hamA x)ᴴ) t
  rw [Matrix.conjTranspose_conjTranspose] at e2
  rw [e1, e2, leftRight_mul, mul_one, mul_one]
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
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma lindbladSuper_hv2 (x : HIdx n k → ℂ) : lindbladSuper (hv2 x) = adS x := by
  classical
  unfold lindbladSuper adS
  -- reduce to a sum over HIdx
  have hsum : ∀ (T : Pauli n × Pauli n → Super (Qubits n) (Qubits n)),
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0), hv2 x P • T P =
        ∑ Q : HIdx n k, (2 * x Q) • T (Q.1, 0) := by
    intro T
    have hsub : Finset.univ.filter (fun P : Pauli n × Pauli n => P.2 = 0 ∧ P.1 ≠ 0 ∧ (support P.1).card ≤ k) ⊆
        Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0) := by
      intro P hP; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.2.1
    rw [← Finset.sum_subset hsub (fun P _ hn => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
      simp [hv2, hamVec_eq_zero_of hn])]
    refine Finset.sum_bij' (fun P hP => (⟨P.1, by simp at hP; exact ⟨hP.2.1, hP.2.2⟩⟩ : HIdx n k))
      (fun Q _ => (Q.1, 0)) ?_ ?_ ?_ ?_ ?_
    · intro P hP; simp
    · intro Q _; simp [Q.2.1, Q.2.2]
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      ext <;> simp [hP.1]
    · intro Q _; rfl
    · rintro ⟨P1, P2⟩ hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      obtain ⟨rfl, h1, h2⟩ := hP
      simp [hv2, hamVec, h1, h2]
  rw [hsum]
  have hterm : ∀ Q : HIdx n k, (2 * x Q) • (leftRight (pauliMatrix Q.1) (pauliMatrix (0 : Pauli n)) -
      (1 / 2 : ℂ) • (leftRight (pauliMatrix (0 : Pauli n) * pauliMatrix Q.1) 1 +
        leftRight 1 (pauliMatrix (0 : Pauli n) * pauliMatrix Q.1))) =
      leftRight (x Q • pauliMatrix Q.1) 1 + leftRight 1 (-(x Q • pauliMatrix Q.1)) := by
    intro Q
    rw [pauliMatrix_zero, Matrix.one_mul, leftRight_smul_left, ← neg_smul, leftRight_smul_right]
    module
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← leftRight_sum_left, ← leftRight_sum_right, Finset.sum_neg_distrib]
  rfl
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma hamA_conjTranspose (lam : HIdx n k → ℂ) (hlam : ∀ P, (lam P).re = 0) : (hamA lam)ᴴ = -hamA lam := by
  unfold hamA
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Matrix.conjTranspose_smul, pauliMatrix_conjTranspose, ← neg_smul]
  congr 1
  apply Complex.ext <;> simp [hlam Q]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
/-- real-time evolution is the Lindbladian evolution with coefficients `2·hamVec λ` -/
theorem rtChannel_eq (lam : HIdx n k → ℂ) (hlam : ∀ P, (lam P).re = 0) (τ : ℝ) :
    rtChannel lam τ = evolution (lindbladSuper (hv2 lam)) τ := by
  unfold rtChannel evolution
  rw [lindbladSuper_hv2, exp_adS]
  have hs1 : (-((τ : ℂ) * Complex.I)) • hamOp lam = (τ : ℂ) • hamA lam := by
    rw [hamOp_eq, smul_smul]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  rw [hs1]
  have hc : (NormedSpace.exp ((τ : ℂ) • hamA lam))ᴴ = NormedSpace.exp ((τ : ℂ) • (-hamA lam)) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hamA_conjTranspose lam hlam]
    congr 2; simp
  rw [← hc]
  funext ij rs
  simp [conjugation, leftRight, Matrix.conjTranspose_apply]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma hv2_params (lam : HIdx n k → ℂ) (hlam : ∀ P, (lam P).re = 0) : IsLindbladParams (hv2 lam) := by
  classical
  refine ⟨fun Q => ?_, fun P hP => ?_, ?_⟩
  · simp [hv2, hamVec]
  · unfold hv2 hamVec
    split_ifs with h
    · simp [hlam]
    · simp
  · have : (fun P Q : {P : Pauli n // P ≠ 0} => hv2 lam (P.1, Q.1)) = 0 := by
      funext P Q; simp [hv2, hamVec, Q.2]
    rw [this]; exact Matrix.PosSemidef.zero
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
/-- every entry is bounded by the local one-norm -/
lemma entry_le_b1 (lam : HIdx n k → ℂ) (Q : HIdx n k) : ‖lam Q‖ ≤ b1Norm (hamVec lam) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, i ∈ support Q.1 := by
    by_contra hc
    push Not at hc
    apply Q.2.1
    funext i
    have := hc i
    unfold support at this; simpa using this
  have hps : pairSupport ((Q.1, 0) : Pauli n × Pauli n) = support Q.1 := by
    unfold pairSupport
    have : support (0 : Pauli n) = ∅ := by ext i; simp [support]
    simp [this]
  have hmem : ((Q.1, 0) : Pauli n × Pauli n) ∈ Finset.univ.filter
      (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Q.2.1, by rw [hps]; exact hi⟩
  have hv : hamVec lam ((Q.1, 0) : Pauli n × Pauli n) = lam Q := by
    unfold hamVec; rw [dif_pos ⟨rfl, Q.2.1, Q.2.2⟩]
  have key : (∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
      ‖hamVec lam P‖) ≤ b1Norm (hamVec lam) := by
    unfold b1Norm
    have := Finset.le_sup (f := fun i : Fin n =>
      ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
        ‖hamVec lam P‖₊) (Finset.mem_univ i)
    have h2 : ((∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
        ‖hamVec lam P‖₊ : ℝ≥0) : ℝ) = ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n =>
          P.1 ≠ 0 ∧ i ∈ pairSupport P), ‖hamVec lam P‖ := by
      rw [NNReal.coe_sum]; rfl
    rw [← h2]
    exact_mod_cast this
  calc ‖lam Q‖ = ‖hamVec lam ((Q.1, 0) : Pauli n × Pauli n)‖ := by rw [hv]
    _ ≤ _ := Finset.single_le_sum (f := fun P => ‖hamVec lam P‖) (fun _ _ => norm_nonneg _) hmem
    _ ≤ _ := key
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
open Classical in
/-- zero branch: the learner halts at once with an empty output -/
theorem reach_zero13 (g ε δ : ℝ) (hz : g ≤ ε ∨ 1 ≤ ε) :
    ∃ z, (∀ (evo : ℝ → Super (Qubits n) (Qubits n)) N s, 12 ≤ N →
        Reach (prog13 k) n evo N (s13 n g ε δ) s → s = z) ∧
      Halted z ∧ z.work ≤ 12 ∧ z.durations = [] ∧ (∀ P, decode n k z P = 0) ∧
      ∀ (evo : ℝ → Super (Qubits n) (Qubits n)) N, 12 ≤ N → ∀ E : MState → Prop,
        mass (prog13 k) n evo N (s13 n g ε δ) E = if E z then 1 else 0 := by
  classical
  obtain ⟨m, z, dz, hm, zpc, zo, z305, zi, zd⟩ := start_zero k n g ε δ hz
  have hzw : z.work = m := by rw [dz.work, s13_work, zero_add]
  refine ⟨haltSt z 305, ?_, by unfold Halted haltSt; rfl, by show z.work + 1 ≤ 12; omega, zd, ?_, ?_⟩
  · intro evo N s hN hs
    obtain ⟨N1, rfl⟩ : ∃ N1, N = (N1 + 1) + m := ⟨N - m - 1, by omega⟩
    rw [dz.reach, reach_succ, branches_halt (by rw [zpc]; exact (pl_Z k).2) zo] at hs
    obtain ⟨b, hbm, -, hb2⟩ := hs
    rw [List.mem_singleton] at hbm; subst hbm
    exact (reach_halted (by unfold Halted haltSt; rfl) _ _).1 hb2
  · intro P
    have ho : (haltSt z 305).output = some 2 := by show some (z.core.ptrs 305) = some 2; rw [z305]
    have hi : (haltSt z 305).intMem 2 = 0 := by show z.intMem 2 = 0; rw [zi, s13_int]; simp
    unfold decode; rw [ho]; simp [hi]
  · intro evo N hN E
    obtain ⟨N1, rfl⟩ : ∃ N1, N = (N1 + 1) + m := ⟨N - m - 1, by omega⟩
    rw [dz.mass, mass_det (branches_halt (by rw [zpc]; exact (pl_Z k).2) zo),
      mass_halted (by unfold Halted haltSt; rfl)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_prefix (s : MState) : ∀ b ∈ branches P n evo s, s.durations <+: b.2.durations := by
  intro b hb
  unfold branches at hb
  split_ifs at hb with h1
  · simp at hb; rw [hb]
  · revert hb
    rcases hP : P[s.core.pc]? with _ | ins
    · simp; intro hb; rw [hb]
    · rcases ins with c | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [hP]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rw [hb]
      · intro hb; simp at hb; rcases hb with hb | hb <;> rw [hb]
      · split_ifs
        · intro hb; simp at hb; rw [hb]
        · intro hb; simp only [List.mem_map] at hb
          obtain ⟨w, _, rfl⟩ := hb
          exact List.prefix_append _ _
      · intro hb; simp at hb; rw [hb]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_prefix : ∀ (m : ℕ) (s x : MState), Reach P n evo m s x → s.durations <+: x.durations := by
  intro m
  induction m with
  | zero => intro s x h; simp only [Reach] at h; rw [h]
  | succ m ih =>
    intro s x h
    rw [reach_succ] at h
    obtain ⟨b, hb, -, hr⟩ := h
    exact (branches_prefix s b hb).trans (ih _ _ hr)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_pos' (hevo : ∀ τ, 0 ≤ τ → IsChannel (evo τ)) (s : MState) :
    ∃ b ∈ branches P n evo s, b.1 ≠ 0 := by
  unfold branches
  split_ifs with h1
  · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
  · rcases hP : P[s.core.pc]? with _ | ins
    · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
    · rcases ins with c | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
      · exact ⟨_, List.mem_cons_self, by simp⟩
      · split_ifs with hc
        · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
        · rename_i addr tm
          set τ := s.core.regs tm
          have hτ : 0 ≤ τ := by
            by_contra hneg; exact hc (Or.inl (lt_of_not_ge hneg))
          set A : Pauli n := fun i => ⟨(s.intMem (s.core.ptrs addr + i)).toNat % 4, Nat.mod_lt _ (by norm_num)⟩
          set v : Qubits n := fun i => decide (s.intMem (s.core.ptrs addr + (n + i)) = 1)
          set B : Pauli n := fun i => ⟨(s.intMem (s.core.ptrs addr + (2 * n + i))).toNat % 4,
            Nat.mod_lt _ (by norm_num)⟩
          have hsum := bornAmp_re_sum (evo τ) (hevo τ hτ) A v B
          obtain ⟨w, -, hw⟩ : ∃ w ∈ (Finset.univ : Finset (Qubits n)), 0 < (bornAmp (evo τ) A v B w).re := by
            by_contra hc'
            push Not at hc'
            have : ∑ w : Qubits n, (bornAmp (evo τ) A v B w).re ≤ 0 :=
              Finset.sum_nonpos fun w hw => hc' w hw
            linarith
          refine ⟨_, List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ w), rfl⟩, ?_⟩
          simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
          exact hw
      · exact ⟨_, List.mem_singleton_self _, one_ne_zero⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma reach_ext' (hevo : ∀ τ, 0 ≤ τ → IsChannel (evo τ)) :
    ∀ (d : ℕ) (s : MState), ∃ y, Reach P n evo d s y := by
  intro d
  induction d with
  | zero => intro s; exact ⟨s, rfl⟩
  | succ d ih =>
    intro s
    obtain ⟨b, hb, hb0⟩ := branches_pos' (P := P) hevo s
    obtain ⟨y, hy⟩ := ih b.2
    exact ⟨y, by rw [reach_succ]; exact ⟨b, hb, hb0, hy⟩⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
/-- the durations of any reachable state are a prefix of those of some state reached later -/
lemma dur_prefix_of (hevo : ∀ τ, 0 ≤ τ → IsChannel (evo τ)) (s0 : MState) (M d : ℕ) (s : MState)
    (hs : Reach P n evo M s0 s) : ∃ y, Reach P n evo (M + d) s0 y ∧ s.durations <+: y.durations := by
  obtain ⟨y, hy⟩ := reach_ext' (P := P) hevo d s
  exact ⟨y, (reach_add d M s0 y).2 ⟨s, hs, hy⟩, reach_prefix d s y hy⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_k (k : ℕ) : ∃ q : ℚ, (1 / (400 * (k : ℝ)) : ℝ) = q := ⟨1 / (400 * k), by push_cast; ring⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma PRE13a_adm : Stmt2.Adm PRE13a := by
  simp [PRE13a, sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu,
    rdi, skp, p2r, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma PRE13b_adm (k : ℕ) : Stmt2.Adm (PRE13b k) := by
  simp only [PRE13b, dblBody13, sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad,
    rsu, rmu, rdi, skp, p2r]
  refine ⟨trivial, trivial, exQ_zero, trivial, ⟨trivial, trivial, trivial, trivial⟩, exQ_k k, trivial,
    ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  exact ⟨1 / 20, by push_cast; ring⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma INIT13_adm : Stmt2.Adm INIT13 := by
  simp [INIT13, initBody13, letBody13, sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn,
    rad, rsu, rmu, rdi, skp, p2r, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma UPD13_adm : Stmt2.Adm UPD13 := by
  simp [UPD13, updBody13, sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn,
    rad, rsu, rmu, rdi, skp, p2r, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem admissible_prog13 (k : ℕ) : Admissible (prog13 k) := by
  intro op hop
  show AdmI op
  unfold prog13 tail13 at hop
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with h1 | ((((((((h2 | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10)
  · rcases List.mem_or_eq_of_mem_set h1 with h | h
    · rcases List.mem_or_eq_of_mem_set h with h | h
      · rcases List.mem_or_eq_of_mem_set h with h | h
        · exact admissible_prog55 k op h
        · subst h; trivial
      · subst h; trivial
    · subst h; trivial
  · exact Stmt2.adm_comp PRE13a PRE13a_adm _ op h2
  · rcases h3 with h | h <;> subst h <;> trivial
  · exact Stmt2.adm_comp (PRE13b k) (PRE13b_adm k) _ op h4
  · subst h5; trivial
  · rcases h6 with h | h <;> subst h <;> trivial
  · exact Stmt2.adm_comp INIT13 INIT13_adm _ op h7
  · subst h8; trivial
  · exact Stmt2.adm_comp UPD13 UPD13_adm _ op h9
  · rcases h10 with h | h | h <;> subst h <;> trivial
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement.H513
set_option maxHeartbeats 16000000 in
theorem theorem_5_13_proof (k : ℕ) (hk : 1 ≤ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ P : Program, Admissible P ∧
      ∀ n : ℕ, 1 ≤ n → ∀ g : ℝ, 0 < g → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ lam : HIdx n k → ℂ, (∀ P, (lam P).re = 0) → b1Norm (hamVec lam) ≤ g →
        (∀ P, ‖lam P‖ ≤ 1) →
        let evo : ℝ → Super (Qubits n) (Qubits n) := fun τ => rtChannel lam τ
        let s₀ : MState := listInput [(n : ℤ)] [g, ε, δ]
        let N : ℕ := ⌈C * (1 + (n : ℝ) ^ k * g ^ 2 / ε ^ 2) * (1 + max 0 (Real.log (1 / ε))) *
          Real.log (2 * n / (δ * min ε 1))⌉₊
        (∀ s, Reach P n evo N s₀ s → Halted s ∧ s.work ≤ N) ∧
        1 - ENNReal.ofReal δ ≤ mass P n evo N s₀ (fun s => Halted s ∧
          ∀ Q : HIdx n k, ‖decode n k s (Q.1, 0) - lam Q‖ ≤ ε) ∧
        ∀ (M : ℕ) (s : MState), Reach P n evo M s₀ s →
          s.durations.sum ≤ C * g * Real.log (2 * n / δ) / ε ^ 2 ∧
          ∀ τ ∈ s.durations, c / g ≤ τ ∧ τ < 1 / (162 * k * g) := by
  obtain ⟨C0, hC0, hcost⟩ := cost13 k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set D : ℝ := 65538 * 32 ^ k * (160000 * k) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C0 + D, 1 / (400 * k), by linarith, by positivity, prog13 k, admissible_prog13 k, ?_⟩
  intro n hn g hg ε hε δ hδ hδ1 lam hlam hB1 hinf evo s₀ N
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : s₀ = s13 n g ε δ := rfl
  have hevo : ∀ τ, 0 ≤ τ → IsChannel (evo τ) := by
    intro τ hτ
    show IsChannel (rtChannel lam τ)
    rw [rtChannel_eq lam hlam τ]
    exact LindbladStructLearn.CPT.evolution_isChannel _ (hv2_params lam hlam) τ hτ
  -- the size of `N`
  set Z : ℝ := (1 + (n : ℝ) ^ k * g ^ 2 / ε ^ 2) * (1 + max 0 (Real.log (1 / ε))) *
    Real.log (2 * n / (δ * min ε 1)) with hZ
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hΛ : (1 / 2 : ℝ) ≤ Real.log (2 * n / (δ * min ε 1)) := by
    refine hl2.trans (Real.log_le_log (by norm_num) ?_)
    have hm0 : 0 < min ε 1 := lt_min hε one_pos
    have hm1 : min ε 1 ≤ 1 := min_le_right _ _
    rw [le_div_iff₀ (by positivity)]
    have : δ * min ε 1 ≤ 1 := by nlinarith
    nlinarith
  have hZ1 : 1 / 2 ≤ Z := by
    have h1 : 1 ≤ 1 + (n : ℝ) ^ k * g ^ 2 / ε ^ 2 := by have : 0 ≤ (n : ℝ) ^ k * g ^ 2 / ε ^ 2 := by positivity
                                                        linarith
    have h2 : 1 ≤ 1 + max 0 (Real.log (1 / ε)) := by have := le_max_left 0 (Real.log (1 / ε)); linarith
    have : 1 ≤ (1 + (n : ℝ) ^ k * g ^ 2 / ε ^ 2) * (1 + max 0 (Real.log (1 / ε))) := by nlinarith
    rw [hZ]; nlinarith
  have hN : N = ⌈(C0 + D) * Z⌉₊ := by
    show ⌈(C0 + D) * (1 + (n : ℝ) ^ k * g ^ 2 / ε ^ 2) * (1 + max 0 (Real.log (1 / ε))) *
      Real.log (2 * n / (δ * min ε 1))⌉₊ = _
    rw [hZ]; ring_nf
  have hN12 : 12 ≤ N := by
    rw [hN]
    have : (12 : ℝ) ≤ (C0 + D) * Z := by nlinarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hlog0 : 0 ≤ Real.log (2 * n / δ) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hδ]; nlinarith
  by_cases hz : g ≤ ε ∨ 1 ≤ ε
  · -- zero branch
    obtain ⟨z, hreach, hzH, hzw, hzd, hdec, hmass⟩ := reach_zero13 (n := n) (k := k) g ε δ hz
    refine ⟨fun s hs => ?_, ?_, fun M s hs => ?_⟩
    · rw [hreach evo N s hN12 hs]; exact ⟨hzH, by omega⟩
    · rw [hmass evo N hN12, if_pos]
      · exact tsub_le_self
      refine ⟨hzH, fun Q => ?_⟩
      rw [hdec, zero_sub, norm_neg]
      rcases hz with h1 | h1
      · exact (entry_le_b1 lam Q).trans (hB1.trans h1)
      · exact (hinf Q).trans h1
    · obtain ⟨y, hy, hpre⟩ := dur_prefix_of hevo s₀ M 12 s hs
      rw [hreach evo (M + 12) y (by omega) hy, hzd] at hpre
      rw [List.prefix_nil.1 hpre]
      refine ⟨?_, fun τ hτ => absurd hτ (by simp)⟩
      simp only [List.sum_nil]
      positivity
  · -- main branch
    push Not at hz
    obtain ⟨hεg, hε1⟩ := hz
    set t : ℝ := 1 / (400 * k) / g with htdef
    set η : ℝ := ε * (1 / 20) with hηdef
    have ht : 0 < t := by rw [htdef]; positivity
    have hη : 0 < η := by rw [hηdef]; positivity
    have h : 0 < (prmOf k n (T13 ε) t η δ).teta := by rw [prm_teta]; positivity
    obtain ⟨Cr, hCr, hNt0⟩ := hcost n hn g ε δ hε hεg hε1 hδ hδ1 h
    have hNt : Ntot13 k n g ε δ Cr ≤ N := by
      refine hNt0.trans ?_
      rw [hN]
      apply Nat.ceil_mono
      have hZ0 : 0 ≤ Z := by linarith
      have e : C0 * (1 + (n : ℝ) ^ k * g ^ 2 / ε ^ 2) * (1 + max 0 (Real.log (1 / ε))) *
          Real.log (2 * n / (δ * min ε 1)) = C0 * Z := by rw [hZ]; ring
      rw [e]
      nlinarith
    refine ⟨fun s hs => ?_, ?_, fun M s hs => ?_⟩
    · obtain ⟨s1, s2, -⟩ := reach_main13 hn hk g ε δ hg hε hδ hδ1 hεg hε1 evo h Cr hCr N hNt s hs
      exact ⟨s1, s2.trans hNt⟩
    · exact prob_main13 hn hk g ε δ hg hε hδ hδ1 hεg hε1 lam hlam hB1 hinf h Cr hCr N hNt
    · obtain ⟨y, hy, hpre⟩ := dur_prefix_of hevo s₀ M (Ntot13 k n g ε δ Cr) s hs
      obtain ⟨-, -, hyd⟩ := reach_main13 hn hk g ε δ hg hε hδ hδ1 hεg hε1 evo h Cr hCr _ (by omega) y hy
      rw [hyd] at hpre
      obtain ⟨l, hl, hsl⟩ := List.sublist_replicate_iff.1 hpre.sublist
      rw [hsl]
      have hkt : (k : ℝ) * g * t = 1 / 400 := by rw [htdef]; field_simp
      have htη1 : t * η ≤ 1 := by
        have h1 : t * g ≤ 1 / 400 := by nlinarith
        have h2 : η ≤ g := by rw [hηdef]; linarith
        nlinarith [mul_le_mul_of_nonneg_left h2 ht.le]
      refine ⟨?_, fun τ hτ => ?_⟩
      · rw [List.sum_replicate, nsmul_eq_mul]
        have hl' : (l : ℝ) ≤ (Mval k n t η δ : ℝ) := Nat.cast_le.2 hl
        have hdb := dur_bound k n hk hn t η δ ht hη htη1 hδ hδ1
        have e : 65538 * 32 ^ k * Real.log (2 * n / δ) / (t * η ^ 2) = D * g * Real.log (2 * n / δ) / ε ^ 2 := by
          rw [hD, htdef, hηdef]; field_simp; ring
        rw [e] at hdb
        calc (l : ℝ) * t ≤ Mval k n t η δ * t := by gcongr
          _ ≤ D * g * Real.log (2 * n / δ) / ε ^ 2 := hdb
          _ ≤ (C0 + D) * g * Real.log (2 * n / δ) / ε ^ 2 := by
            gcongr; linarith
      · rw [List.mem_replicate] at hτ
        rw [hτ.2]
        constructor
        · rw [htdef]
        · rw [div_div]
          apply one_div_lt_one_div_of_lt (by positivity)
          nlinarith
end LindbladStructLearn.Supplement

namespace LindbladStructLearn.Supplement
open LindbladTolerant.Testing LindbladStructLearn
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ P : Program, Admissible P ∧
      ∀ n : ℕ, 1 ≤ n → ∀ g : ℝ, 0 < g → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ lam : HIdx n k → ℂ, (∀ P, (lam P).re = 0) → b1Norm (hamVec lam) ≤ g →
        (∀ P, ‖lam P‖ ≤ 1) →
        let evo : ℝ → Super (Qubits n) (Qubits n) := fun τ => rtChannel lam τ
        let s₀ : MState := listInput [(n : ℤ)] [g, ε, δ]
        let N : ℕ := ⌈C * (1 + (n : ℝ) ^ k * g ^ 2 / ε ^ 2) * (1 + max 0 (Real.log (1 / ε))) *
          Real.log (2 * n / (δ * min ε 1))⌉₊
        (∀ s, Reach P n evo N s₀ s → Halted s ∧ s.work ≤ N) ∧
        1 - ENNReal.ofReal δ ≤ mass P n evo N s₀ (fun s => Halted s ∧
          ∀ Q : HIdx n k, ‖decode n k s (Q.1, 0) - lam Q‖ ≤ ε) ∧
        ∀ (M : ℕ) (s : MState), Reach P n evo M s₀ s →
          s.durations.sum ≤ C * g * Real.log (2 * n / δ) / ε ^ 2 ∧
          ∀ τ ∈ s.durations, c / g ≤ τ ∧ τ < 1 / (162 * k * g) :=
  LindbladStructLearn.Supplement.theorem_5_13_proof k hk
end LindbladStructLearn.Supplement
