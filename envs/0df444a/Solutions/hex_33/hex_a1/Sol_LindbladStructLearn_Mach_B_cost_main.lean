-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.cost_main
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:32.343932+00:00
-- url     : https://prove2.me/submissions/8130a87e-ff6f-4dd2-b923-0caa38b88c68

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
import Theorems.hex_b9.hex_b7.Thm_LindbladStructLearn_Mach_B_roundCost_le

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
lemma rad_pos (k n : ℕ) (hn : 1 ≤ n) (i : ℕ) : 0 < rad k n i := by
  unfold rad; split_ifs <;> omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Kc_pos (k n : ℕ) (hn : 1 ≤ n) : 0 < Kc k n :=
  Finset.prod_pos (fun i _ => rad_pos k n hn i)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Kc_eq (k n : ℕ) : Kc k n = (k + 1) * n ^ k * 16 ^ k := by
  unfold Kc
  rw [Finset.prod_range_succ', show 3 * k = k + 2 * k by ring, Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range k, rad k n (x + 1) = n ^ k := by
    have : ∀ x ∈ Finset.range k, rad k n (x + 1) = n := by
      intro x hx
      simp only [Finset.mem_range] at hx
      unfold rad; rw [if_neg (by omega), if_pos (by omega)]
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]
  have h2 : ∏ x ∈ Finset.range (2 * k), rad k n (k + x + 1) = 16 ^ k := by
    have : ∀ x ∈ Finset.range (2 * k), rad k n (k + x + 1) = 4 := by
      intro x _
      unfold rad; rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range, pow_mul]
    norm_num
  rw [h1, h2]
  simp [rad]; ring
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma nbits_le (N : ℕ) : nbits N ≤ N := Nat.find_min' _ Nat.lt_two_pow_self.le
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma jN_spec (X : ℝ) : X ≤ 2 ^ jN X := Nat.find_spec (j_exists X)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma jN_pos (X : ℝ) (hX : 1 < X) : 1 ≤ jN X := by
  by_contra h; push_neg at h
  have h0 : jN X = 0 := by omega
  have := jN_spec X; rw [h0] at this; norm_num at this; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma X1_gt (k n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : 1 < X1 k n δ := by
  unfold X1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h16 : (1 : ℝ) ≤ (n : ℝ) * 16 := by linarith
  have hp := one_le_pow₀ (n := k) h16
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) * ((n : ℝ) * 16) ^ k := by nlinarith
  rw [lt_div_iff₀ hδ]; nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma Kc_real (k n : ℕ) : (Kc k n : ℝ) = ((k : ℝ) + 1) * ((n : ℝ) * 16) ^ k := by
  rw [Kc_eq]; push_cast; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma C2_summable : Summable (fun j : ℕ => (j : ℝ) ^ 2 * (3 / 4 : ℝ) ^ j) := by
  have := summable_pow_mul_geometric_of_norm_lt_one 2 (r := (3 / 4 : ℝ)) (by norm_num [abs_of_pos])
  exact this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma levS_le (m : ℝ) (hm : 0 < m) (Γ : ℕ) : (levS (mlev m) Γ : ℝ) ≤ C2 * m + (Γ : ℝ) ^ 3 := by
  unfold levS; push_cast
  have hterm : ∀ l ∈ Finset.range Γ, ((mlev m (l + 1) : ℕ) : ℝ) * ((l : ℝ) + 1) ^ 2 ≤
      m * (((l + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (l + 1)) + (Γ : ℝ) ^ 2 := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    have hc : ((mlev m (l + 1) : ℕ) : ℝ) ≤ m * (3 / 4) ^ (l + 1) + 1 := by
      unfold mlev; have := Nat.ceil_lt_add_one (show 0 ≤ m * (3 / 4 : ℝ) ^ (l + 1) by positivity); linarith
    have hl2 : ((l : ℝ) + 1) ^ 2 ≤ (Γ : ℝ) ^ 2 := by
      have : (l : ℝ) + 1 ≤ Γ := by exact_mod_cast hl'
      exact pow_le_pow_left₀ (by positivity) this 2
    push_cast
    nlinarith [sq_nonneg ((l : ℝ) + 1)]
  calc ∑ l ∈ Finset.range Γ, ((mlev m (l + 1) : ℕ) : ℝ) * ((l : ℝ) + 1) ^ 2
      ≤ ∑ l ∈ Finset.range Γ, (m * (((l + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (l + 1)) + (Γ : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = m * ∑ l ∈ Finset.range Γ, (((l + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (l + 1)) + (Γ : ℝ) ^ 3 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ m * C2 + (Γ : ℝ) ^ 3 := by
        gcongr
        unfold C2
        calc ∑ l ∈ Finset.range Γ, (((l + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (l + 1))
            = ∑ j ∈ (Finset.range Γ).map ⟨(· + 1), add_left_injective 1⟩, ((j : ℝ) ^ 2 * (3 / 4 : ℝ) ^ j) := by
              rw [Finset.sum_map]; rfl
          _ ≤ _ := C2_summable.sum_le_tsum _ (fun j _ => by positivity)
    _ = C2 * m + (Γ : ℝ) ^ 3 := by ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
/-- a bound for `j³ (9/16)^j` -/
lemma cube_geom_bdd : ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, (j : ℝ) ^ 3 * (9 / 16 : ℝ) ^ j ≤ B := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (r := (9 / 16 : ℝ)) (by norm_num [abs_of_pos])
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨max B 1, by positivity, fun j => le_trans (hB ⟨j, rfl⟩) (le_max_left _ _)⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma gam_cube (B : ℝ) (hB : ∀ j : ℕ, (j : ℝ) ^ 3 * (9 / 16 : ℝ) ^ j ≤ B) (θ : ℝ) (hθ : 0 < θ) :
    ((gamN 3 θ hθ : ℕ) : ℝ) ^ 3 * θ ^ 2 ≤ 16 * B := by
  set Γ := gamN 3 θ hθ
  rcases Nat.eq_zero_or_pos Γ with h0 | hpos
  · rw [h0]; simp
    have := hB 0; simp at this; linarith
  · have hmin := Nat.find_min (gam_exists 3 θ hθ) (show Γ - 1 < Γ by omega)
    push_neg at hmin
    have e : (Γ - 1 : ℕ) + 1 = Γ := by omega
    have hθ2 : θ ^ 2 ≤ 9 * ((3 / 4 : ℝ) ^ (Γ - 1)) ^ 2 := by
      have : θ ≤ 3 * (3 / 4 : ℝ) ^ (Γ - 1) := hmin.le
      nlinarith
    have hp1 : ((3 / 4 : ℝ) ^ (Γ - 1)) ^ 2 = (9 / 16 : ℝ) ^ (Γ - 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hp2 : (9 / 16 : ℝ) ^ Γ = (9 / 16 : ℝ) ^ (Γ - 1) * (9 / 16) := by rw [← pow_succ, e]
    have hpow : ((3 / 4 : ℝ) ^ (Γ - 1)) ^ 2 = (16 / 9) * (9 / 16 : ℝ) ^ Γ := by
      rw [hp1, hp2]; ring
    have hb := hB Γ
    calc ((Γ : ℕ) : ℝ) ^ 3 * θ ^ 2 ≤ ((Γ : ℕ) : ℝ) ^ 3 * (9 * ((16 / 9) * (9 / 16 : ℝ) ^ Γ)) := by
          rw [← hpow]; exact mul_le_mul_of_nonneg_left hθ2 (by positivity)
      _ = 16 * (((Γ : ℕ) : ℝ) ^ 3 * (9 / 16 : ℝ) ^ Γ) := by ring
      _ ≤ 16 * B := by linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma jN_le_log (X : ℝ) (hX : 1 < X) : (jN X : ℝ) ≤ Real.log X / Real.log 2 + 1 := by
  set J := jN X
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlX : 0 < Real.log X := Real.log_pos hX
  rcases Nat.eq_zero_or_pos J with h0 | hpos
  · rw [h0]; push_cast; have : 0 ≤ Real.log X / Real.log 2 := by positivity
    linarith
  · have hmin := Nat.find_min (j_exists X) (show J - 1 < J by omega)
    push_neg at hmin
    have h1 : ((J - 1 : ℕ) : ℝ) * Real.log 2 < Real.log X := by
      rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) hmin
    have e : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub hpos]; simp
    rw [e] at h1
    have := (lt_div_iff₀ hl2).2 h1
    linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma cA_nonneg (k : ℕ) : 0 ≤ cA k := by
  unfold cA
  apply div_nonneg _ (Real.log_pos (by norm_num)).le
  apply Real.log_nonneg
  have : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma log_X_le (k n : ℕ) (hn : 1 ≤ n) (T' δ : ℝ) (hT : 1 ≤ T') (hδ : 0 < δ) (hδ1 : δ < 1) :
    Real.log (((k : ℝ) + 1) * ((n : ℝ) * 16) ^ k * T' * 8 / δ) ≤ (cA k + k + 1) * Real.log (2 * n * T' / δ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hlT : 0 ≤ Real.log T' := Real.log_nonneg hT
  have hlδ : Real.log δ < 0 := Real.log_neg hδ hδ1
  have hp16 : (0 : ℝ) < 16 ^ k := by positivity
  have e1 : Real.log (((k : ℝ) + 1) * ((n : ℝ) * 16) ^ k * T' * 8 / δ) =
      Real.log (8 * ((k : ℝ) + 1) * 16 ^ k) + k * Real.log n + Real.log T' - Real.log δ := by
    rw [Real.log_div (by positivity) hδ.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  have e2 : Real.log (2 * n * T' / δ) = Real.log 2 + Real.log n + Real.log T' - Real.log δ := by
    rw [Real.log_div (by positivity) hδ.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
  rw [e1, e2]
  have hA : Real.log (8 * ((k : ℝ) + 1) * 16 ^ k) = cA k * Real.log 2 := by
    unfold cA; field_simp
  rw [hA]
  have hcA := cA_nonneg k
  have hk : (0 : ℝ) ≤ k := by positivity
  nlinarith [mul_nonneg hcA hln, mul_nonneg hcA hlT, mul_nonneg hcA (show 0 ≤ -Real.log δ by linarith),
    mul_nonneg hk hl2.le, mul_nonneg hk hlT, mul_nonneg hk (show 0 ≤ -Real.log δ by linarith)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma n_le_Kc (k n : ℕ) (hk : 1 ≤ k) : n ≤ Kc k n := by
  rw [Kc_eq]
  have h1 : n ≤ n ^ k := Nat.le_self_pow (by omega) n
  have h2 : n ^ k ≤ (k + 1) * n ^ k := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : (k + 1) * n ^ k ≤ (k + 1) * n ^ k * 16 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma phase1Cost_le (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t η δ : ℝ) :
    phase1Cost k n t η δ ≤ 1000 * (k + 1) * Kc k n * (Mval k n t η δ + jN (X1 k n δ) + 1) := by
  have hK1 : 1 ≤ Kc k n := Kc_pos k n hn
  have hnK : n ≤ Kc k n := n_le_Kc k n hk
  unfold phase1Cost preCost tailCost copyCost
  set M := Mval k n t η δ
  set J := jN (X1 k n δ)
  set K := Kc k n
  have h1 : n * M ≤ K * M := Nat.mul_le_mul_right _ hnK
  nlinarith [Nat.zero_le (k * K * M), Nat.zero_le (K * M), Nat.zero_le (k * K), Nat.zero_le (K * J),
    Nat.zero_le (k * K * J), Nat.zero_le (k * J)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma prm_teta (k n T : ℕ) (t η δ : ℝ) : (prmOf k n T t η δ).teta = t * η := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma X_gt (k n T : ℕ) (hn : 1 ≤ n) (t η δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : 1 < (prmOf k n T t η δ).X := by
  unfold RParams.X prmOf
  simp only
  have hK : (1 : ℝ) ≤ (Kc k n : ℝ) := by exact_mod_cast Kc_pos k n hn
  have hT : (1 : ℝ) ≤ ((max (T : ℤ) 1 : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
  rw [lt_div_iff₀ hδ]; nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma m_pos (k n T : ℕ) (hn : 1 ≤ n) (t η δ : ℝ) (htη : 0 < t * η) (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < (prmOf k n T t η δ).m := by
  unfold RParams.m RParams.J
  have := jN_pos _ (X_gt k n T hn t η δ hδ hδ1)
  have : (1 : ℝ) ≤ (jN (prmOf k n T t η δ).X : ℝ) := by exact_mod_cast this
  rw [prm_teta]; positivity
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma C2_nonneg : 0 ≤ C2 := tsum_nonneg (fun j => by positivity)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma nbits_le_self (N : ℕ) : nbits N ≤ N := nbits_le N
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
/-- the bound for `jN` of the round parameter -/
lemma J_le (k n T : ℕ) (hn : 1 ≤ n) (t η δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ((prmOf k n T t η δ).J : ℝ) ≤ (cA k + k + 2) / Real.log 2 * Real.log (2 * n * max (T : ℝ) 1 / δ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT : (1 : ℝ) ≤ max (T : ℝ) 1 := le_max_right _ _
  set L := Real.log (2 * n * max (T : ℝ) 1 / δ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; nlinarith
  have hX : (prmOf k n T t η δ).X = ((k : ℝ) + 1) * ((n : ℝ) * 16) ^ k * max (T : ℝ) 1 * 8 / δ := by
    unfold RParams.X prmOf; simp only; rw [Kc_real]; push_cast; ring
  have h1 := jN_le_log _ (X_gt k n T hn t η δ hδ hδ1)
  have h2 := log_X_le k n hn (max (T : ℝ) 1) δ hT hδ hδ1
  rw [← hX] at h2
  unfold RParams.J
  have h3 : Real.log (prmOf k n T t η δ).X / Real.log 2 ≤ (cA k + k + 1) * L / Real.log 2 :=
    div_le_div_of_nonneg_right h2 hl2.le
  have h4 : (1 : ℝ) ≤ L / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
  have e : (cA k + k + 2) / Real.log 2 * L = (cA k + k + 1) * L / Real.log 2 + L / Real.log 2 := by
    field_simp; ring
  rw [e]; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma J1_le (k n T : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (jN (X1 k n δ) : ℝ) ≤ (cA k + k + 2) / Real.log 2 * Real.log (2 * n * max (T : ℝ) 1 / δ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT : (1 : ℝ) ≤ max (T : ℝ) 1 := le_max_right _ _
  set L := Real.log (2 * n * max (T : ℝ) 1 / δ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : Real.log (2 * n * 1 / δ) ≤ L := by
    apply Real.log_le_log (by rw [mul_one]; positivity)
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith
  have hL : Real.log 2 ≤ Real.log (2 * n * 1 / δ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have hX : X1 k n δ = ((k : ℝ) + 1) * ((n : ℝ) * 16) ^ k * 1 * 8 / δ := by unfold X1; ring
  have h1 := jN_le_log _ (X1_gt k n hn δ hδ hδ1)
  have h2 := log_X_le k n hn 1 δ le_rfl hδ hδ1
  rw [← hX] at h2
  have h3 : Real.log (X1 k n δ) / Real.log 2 ≤ (cA k + k + 1) * L / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hl2.le
    have := mul_le_mul_of_nonneg_left hL0 (show 0 ≤ cA k + k + 1 by have := cA_nonneg k; positivity)
    linarith
  have h4 : (1 : ℝ) ≤ L / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
  have e : (cA k + k + 2) / Real.log 2 * L = (cA k + k + 1) * L / Real.log 2 + L / Real.log 2 := by
    field_simp; ring
  rw [e]; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
lemma Kc_real' (k n : ℕ) : (Kc k n : ℝ) = ((k : ℝ) + 1) * 16 ^ k * (n : ℝ) ^ k := by
  rw [Kc_real]; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
set_option maxHeartbeats 4000000 in
lemma round_real (k n T : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t η δ : ℝ) (htη : 0 < t * η) (htη1 : t * η ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (h : 0 < (prmOf k n T t η δ).teta) (B0 : ℝ) (hB0 : 0 < B0)
    (hB : ∀ j : ℕ, (j : ℝ) ^ 3 * (9 / 16 : ℝ) ^ j ≤ B0) (v0 : MState) (hv0 : maxbp v0 n ≤ nbits (Kc k n)) :
    (roundCost n k (prmOf k n T t η δ) h v0 : ℝ) ≤
      12000 * ((k : ℝ) + 1) * (((k : ℝ) + 1) * 16 ^ k) * (768 * C2 + 2048 * B0 + 3) *
        ((cA k + k + 2) / Real.log 2) * (n : ℝ) ^ k * Real.log (2 * n * max (T : ℝ) 1 / δ) * (1 / (t * η) ^ 2) := by
  set P := prmOf k n T t η δ
  have hm := m_pos k n T hn t η δ htη hδ hδ1
  have hR := roundCost_le n k P h v0 hm
  set S := levS (mlev P.m) (P.Gam h)
  set J := P.J
  set Γ := P.Gam h
  set K := Kc k n
  set B := maxbp v0 n
  set a : ℝ := 1 / (t * η) ^ 2 with ha_def
  set L := Real.log (2 * n * max (T : ℝ) 1 / δ)
  set cJ := (cA k + k + 2) / Real.log 2
  have ha : 1 ≤ a := by rw [ha_def, le_div_iff₀ (by positivity)]; nlinarith
  have hJ := J_le k n T hn t η δ hδ hδ1
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast jN_pos _ (X_gt k n T hn t η δ hδ hδ1)
  have hS := levS_le P.m hm Γ
  have hmJ : P.m = 768 * J * a := by
    show (J : ℝ) * 768 / (P.teta * P.teta) = _
    rw [ha_def, show P.teta = t * η from rfl]; field_simp
  have hG := gam_cube B0 hB (P.teta / 8) (by positivity)
  have hG' : (Γ : ℝ) ^ 3 ≤ 1024 * B0 * a := by
    have e : (P.teta / 8) ^ 2 = (t * η) ^ 2 / 64 := by rw [show P.teta = t * η from rfl]; ring
    have hθ : (0 : ℝ) < (t * η) ^ 2 := by positivity
    have h3 : ((Γ : ℕ) : ℝ) ^ 3 * ((t * η) ^ 2 / 64) ≤ 16 * B0 := by rw [← e]; exact hG
    rw [ha_def]
    have htη0 : t * η ≠ 0 := htη.ne'
    have hone : ((t * η) ^ 2 / 64) * (64 / (t * η) ^ 2) = 1 := by field_simp; exact div_self htη0
    have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 64 / (t * η) ^ 2 by positivity)
    rw [mul_assoc, hone, mul_one] at h4
    calc ((Γ : ℕ) : ℝ) ^ 3 ≤ 16 * B0 * (64 / (t * η) ^ 2) := h4
      _ = 1024 * B0 * (1 / (t * η) ^ 2) := by ring
  have hΓ2 : ((Γ * Γ : ℕ) : ℝ) ≤ (Γ : ℝ) ^ 3 + 1 := by
    have : Γ * Γ ≤ Γ * Γ * Γ + 1 := by
      rcases Nat.eq_zero_or_pos Γ with h0 | h0
      · rw [h0]; simp
      · nlinarith
    have : ((Γ * Γ : ℕ) : ℝ) ≤ ((Γ * Γ * Γ + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  have hBK : (B : ℝ) ≤ K := by exact_mod_cast hv0.trans (nbits_le_self _)
  have hnK : (n : ℝ) ≤ K := by exact_mod_cast n_le_Kc k n hk
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Kc_pos k n hn
  have hC2 := C2_nonneg
  -- the bracket
  have hY : ((S + J + Γ * Γ + 1 : ℕ) : ℝ) ≤ (768 * C2 + 2048 * B0 + 3) * J * a := by
    push_cast
    have h1 : (S : ℝ) ≤ C2 * (768 * J * a) + 1024 * B0 * a := by rw [← hmJ]; linarith
    have hΓ2' : ((Γ : ℝ) * Γ) ≤ 1024 * B0 * a + 1 := by
      have := hΓ2; push_cast at this; linarith
    have hJa : (J : ℝ) ≤ J * a := le_mul_of_one_le_right (by linarith) ha
    have hBa : B0 * a ≤ B0 * (J * a) := by
      apply mul_le_mul_of_nonneg_left _ hB0.le; nlinarith
    have h2a : (2 : ℝ) ≤ 2 * (J * a) := by linarith
    linarith
  have hX : ((Kc k n + n + maxbp v0 n + 1 : ℕ) : ℝ) ≤ 4 * K := by push_cast; linarith
  have hR' : (roundCost n k P h v0 : ℝ) ≤ 3000 * ((k : ℝ) + 1) * (4 * K) * ((768 * C2 + 2048 * B0 + 3) * J * a) := by
    have := (Nat.cast_le (α := ℝ)).2 hR
    push_cast at this hX hY
    calc (roundCost n k P h v0 : ℝ) ≤ 3000 * ((k : ℝ) + 1) * ((K : ℝ) + n + B + 1) * ((S : ℝ) + J + Γ * Γ + 1) := this
      _ ≤ 3000 * ((k : ℝ) + 1) * (4 * K) * ((768 * C2 + 2048 * B0 + 3) * J * a) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) hY (by positivity) (by positivity)
  rw [Kc_real'] at hR'
  have hJL : (J : ℝ) * a ≤ cJ * L * a := mul_le_mul_of_nonneg_right hJ (by positivity)
  calc (roundCost n k P h v0 : ℝ) ≤ 3000 * ((k : ℝ) + 1) * (4 * (((k : ℝ) + 1) * 16 ^ k * (n : ℝ) ^ k)) *
        ((768 * C2 + 2048 * B0 + 3) * J * a) := hR'
    _ ≤ 3000 * ((k : ℝ) + 1) * (4 * (((k : ℝ) + 1) * 16 ^ k * (n : ℝ) ^ k)) *
        ((768 * C2 + 2048 * B0 + 3) * (cJ * L * a)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hJL (by positivity)
    _ = _ := by ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
set_option maxHeartbeats 4000000 in
lemma phase1_real (k n T : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (t η δ : ℝ) (htη : 0 < t * η) (htη1 : t * η ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    (phase1Cost k n t η δ : ℝ) ≤ 1000 * ((k : ℝ) + 1) * (((k : ℝ) + 1) * 16 ^ k) * (4099 * 16 ^ k) *
      ((cA k + k + 2) / Real.log 2) * (n : ℝ) ^ k * Real.log (2 * n * max (T : ℝ) 1 / δ) * (1 / (t * η) ^ 2) := by
  have hP := phase1Cost_le k n hk hn t η δ
  set a : ℝ := 1 / (t * η) ^ 2 with ha_def
  set L := Real.log (2 * n * max (T : ℝ) 1 / δ)
  set cJ := (cA k + k + 2) / Real.log 2
  set J1 := jN (X1 k n δ)
  have ha : 1 ≤ a := by rw [ha_def, le_div_iff₀ (by positivity)]; nlinarith
  have hJ1 := J1_le k n T hn δ hδ hδ1
  have hJ1p : (1 : ℝ) ≤ J1 := by exact_mod_cast jN_pos _ (X1_gt k n hn δ hδ hδ1)
  have h16 : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
  have hM : (Mval k n t η δ : ℝ) ≤ 4096 * 16 ^ k * J1 * a + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (J1 : ℝ) * 4096 * 16 ^ k / ((t * η) * (t * η)) by positivity)
    show ((⌈(J1 : ℝ) * 4096 * 16 ^ k / ((t * η) * (t * η))⌉₊ : ℕ) : ℝ) ≤ _
    have e : (J1 : ℝ) * 4096 * 16 ^ k / ((t * η) * (t * η)) = 4096 * 16 ^ k * J1 * a := by
      rw [ha_def]; field_simp
    rw [e] at this ⊢; linarith
  have hB : (Mval k n t η δ : ℝ) + J1 + 1 ≤ 4099 * 16 ^ k * (J1 * a) := by
    have hqa : (1 : ℝ) ≤ 16 ^ k * a := one_le_mul_of_one_le_of_one_le h16 ha
    have hQ : (1 : ℝ) ≤ J1 * (16 ^ k * a) := one_le_mul_of_one_le_of_one_le hJ1p hqa
    have h1 : (J1 : ℝ) ≤ J1 * (16 ^ k * a) := le_mul_of_one_le_right (by linarith) hqa
    have e1 : 4096 * 16 ^ k * (J1 : ℝ) * a = 4096 * (J1 * (16 ^ k * a)) := by ring
    have e2 : 4099 * 16 ^ k * ((J1 : ℝ) * a) = 4099 * (J1 * (16 ^ k * a)) := by ring
    rw [e1] at hM; rw [e2]
    linarith
  have hK : (Kc k n : ℝ) = ((k : ℝ) + 1) * 16 ^ k * (n : ℝ) ^ k := Kc_real' k n
  have hP' : (phase1Cost k n t η δ : ℝ) ≤ 1000 * ((k : ℝ) + 1) * Kc k n * ((Mval k n t η δ : ℝ) + J1 + 1) := by
    exact_mod_cast hP
  rw [hK] at hP'
  have hJa : (J1 : ℝ) * a ≤ cJ * L * a := mul_le_mul_of_nonneg_right hJ1 (by positivity)
  calc (phase1Cost k n t η δ : ℝ) ≤ 1000 * ((k : ℝ) + 1) * (((k : ℝ) + 1) * 16 ^ k * (n : ℝ) ^ k) *
        ((Mval k n t η δ : ℝ) + J1 + 1) := hP'
    _ ≤ 1000 * ((k : ℝ) + 1) * (((k : ℝ) + 1) * 16 ^ k * (n : ℝ) ^ k) * (4099 * 16 ^ k * (cJ * L * a)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hB.trans (mul_le_mul_of_nonneg_left hJa (by positivity))
    _ = _ := by ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
theorem cost_main (k : ℕ) (hk : 1 ≤ k) : ∃ Ck : ℝ, 0 < Ck ∧ ∀ n : ℕ, 1 ≤ n → ∀ t η δ : ℝ, 0 < t * η → t * η ≤ 1 →
    0 < δ → δ < 1 → ∀ T : ℕ, ∀ h : 0 < (prmOf k n T t η δ).teta,
    ∃ Cr : ℕ, (∀ v0, maxbp v0 n ≤ nbits (Kc k n) → roundCost n k (prmOf k n T t η δ) h v0 ≤ Cr) ∧
      Cr ≤ ⌈Ck * (n : ℝ) ^ k * max (T : ℝ) 1 / (t * η) ^ 2 * Real.log (2 * n * max (T : ℝ) 1 / δ)⌉₊ ∧
      phase1Cost k n t η δ + T * Cr ≤
        ⌈Ck * (n : ℝ) ^ k * max (T : ℝ) 1 / (t * η) ^ 2 * Real.log (2 * n * max (T : ℝ) 1 / δ)⌉₊ := by
  obtain ⟨B0, hB0, hB⟩ := cube_geom_bdd
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcA := cA_nonneg k
  set cJ := (cA k + k + 2) / Real.log 2 with hcJ
  have hcJ0 : 0 < cJ := by positivity
  have hcJ1 : 2 ≤ cJ * Real.log 2 := by rw [hcJ]; field_simp; linarith [show (0 : ℝ) ≤ k by positivity]
  set D : ℝ := 768 * C2 + 2048 * B0 + 3
  have hD : 3 ≤ D := by have := C2_nonneg; linarith
  set Cr0 : ℝ := 12000 * ((k : ℝ) + 1) * (((k : ℝ) + 1) * 16 ^ k) * D * cJ
  set P0 : ℝ := 1000 * ((k : ℝ) + 1) * (((k : ℝ) + 1) * 16 ^ k) * (4099 * 16 ^ k) * cJ
  have hCr0 : 0 < Cr0 := by positivity
  have hP0 : 0 < P0 := by positivity
  refine ⟨2 * Cr0 + P0, by positivity, ?_⟩
  intro n hn t η δ htη htη1 hδ hδ1 T h
  set T' := max (T : ℝ) 1
  set L := Real.log (2 * n * T' / δ)
  set a : ℝ := 1 / (t * η) ^ 2 with ha_def
  have hT' : (1 : ℝ) ≤ T' := le_max_right _ _
  have hTT : (T : ℝ) ≤ T' := le_max_left _ _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnk : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ hn'
  have hL : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; nlinarith
  have ha : 1 ≤ a := by rw [ha_def, le_div_iff₀ (by positivity)]; nlinarith
  set Crr : ℝ := Cr0 * (n : ℝ) ^ k * L * a
  have hCrr1 : 1 ≤ Crr := by
    have h1 : 2 ≤ cJ * L := le_trans hcJ1 (mul_le_mul_of_nonneg_left hL hcJ0.le)
    have h16 : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k by positivity]
    have h2 : 1 ≤ 12000 * ((k : ℝ) + 1) * (((k : ℝ) + 1) * 16 ^ k) * D := by
      have a1 : (1 : ℝ) ≤ 12000 * ((k : ℝ) + 1) := by linarith
      have a2 : (1 : ℝ) ≤ ((k : ℝ) + 1) * 16 ^ k := one_le_mul_of_one_le_of_one_le hk1 h16
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) (by linarith)
    have : Crr = (12000 * ((k : ℝ) + 1) * (((k : ℝ) + 1) * 16 ^ k) * D) * (cJ * L) * ((n : ℝ) ^ k * a) := by ring
    rw [this]
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ k * a := one_le_mul_of_one_le_of_one_le hnk ha
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 (by linarith)) h3
  set W : ℝ := (2 * Cr0 + P0) * (n : ℝ) ^ k * T' / (t * η) ^ 2 * L
  have hW : W = (2 * Cr0 + P0) * (n : ℝ) ^ k * T' * L * a := by
    show (2 * Cr0 + P0) * (n : ℝ) ^ k * T' / (t * η) ^ 2 * L = _
    rw [ha_def]; field_simp
  have hL0 : 0 ≤ L := by linarith
  have hnL : 0 ≤ (n : ℝ) ^ k * L * a := by positivity
  have hCW : Crr ≤ W := by
    rw [hW]
    have : Crr = Cr0 * ((n : ℝ) ^ k * L * a) := by ring
    rw [this]
    have e : (2 * Cr0 + P0) * (n : ℝ) ^ k * T' * L * a = (2 * Cr0 + P0) * T' * ((n : ℝ) ^ k * L * a) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hnL
    nlinarith
  have hceil : (⌈Crr⌉₊ : ℝ) ≤ 2 * Crr := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Crr by linarith); linarith
  refine ⟨⌈Crr⌉₊, fun v0 hv0 => ?_, ?_, ?_⟩
  · have h1 := round_real k n T hk hn t η δ htη htη1 hδ hδ1 h B0 hB0 hB v0 hv0
    have h2 : (roundCost n k (prmOf k n T t η δ) h v0 : ℝ) ≤ (⌈Crr⌉₊ : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil Crr)
      refine le_trans h1 (le_of_eq ?_)
      ring
    exact_mod_cast h2
  · exact Nat.ceil_le_ceil hCW
  · have h1 := phase1_real k n T hk hn t η δ htη htη1 hδ hδ1
    have h2 : ((phase1Cost k n t η δ + T * ⌈Crr⌉₊ : ℕ) : ℝ) ≤ W := by
      push_cast
      have hp : (phase1Cost k n t η δ : ℝ) ≤ P0 * T' * ((n : ℝ) ^ k * L * a) := by
        refine h1.trans ?_
        have e : 1000 * ((k : ℝ) + 1) * (((k : ℝ) + 1) * 16 ^ k) * (4099 * 16 ^ k) * cJ * (n : ℝ) ^ k * L * a =
          P0 * ((n : ℝ) ^ k * L * a) := by ring
        rw [e]
        apply mul_le_mul_of_nonneg_right _ hnL
        nlinarith
      have hc : (T : ℝ) * (⌈Crr⌉₊ : ℝ) ≤ 2 * Cr0 * T' * ((n : ℝ) ^ k * L * a) := by
        have : (T : ℝ) * (⌈Crr⌉₊ : ℝ) ≤ T' * (2 * Crr) :=
          mul_le_mul hTT hceil (by positivity) (by linarith)
        refine this.trans (le_of_eq ?_)
        ring
      rw [hW]
      have e : (2 * Cr0 + P0) * (n : ℝ) ^ k * T' * L * a = P0 * T' * ((n : ℝ) ^ k * L * a) +
        2 * Cr0 * T' * ((n : ℝ) ^ k * L * a) := by ring
      rw [e]; linarith
    have := h2.trans (Nat.le_ceil W)
    exact_mod_cast this
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
theorem _root_.solution :
    ∀ (k : ℕ) (hk : 1 ≤ k),
    ∃ Ck : ℝ, 0 < Ck ∧ ∀ n : ℕ, 1 ≤ n → ∀ t η δ : ℝ, 0 < t * η → t * η ≤ 1 →
    0 < δ → δ < 1 → ∀ T : ℕ, ∀ h : 0 < (prmOf k n T t η δ).teta,
    ∃ Cr : ℕ, (∀ v0, maxbp v0 n ≤ nbits (Kc k n) → roundCost n k (prmOf k n T t η δ) h v0 ≤ Cr) ∧
      Cr ≤ ⌈Ck * (n : ℝ) ^ k * max (T : ℝ) 1 / (t * η) ^ 2 * Real.log (2 * n * max (T : ℝ) 1 / δ)⌉₊ ∧
      phase1Cost k n t η δ + T * Cr ≤
        ⌈Ck * (n : ℝ) ^ k * max (T : ℝ) 1 / (t * η) ^ 2 * Real.log (2 * n * max (T : ℝ) 1 / δ)⌉₊ :=
  @LindbladStructLearn.Mach.B.cost_main
end LindbladStructLearn.Mach.B
