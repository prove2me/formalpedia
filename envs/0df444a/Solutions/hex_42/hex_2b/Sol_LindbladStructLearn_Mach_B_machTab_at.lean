-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.machTab_at
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:15:12.432216+00:00
-- url     : https://prove2.me/submissions/a9b77238-9fb4-4488-8843-4aef5b34e0ef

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
lemma Dseq_succ (k n j : ℕ) : Dseq k n (j + 1) = succD k n (Dseq k n j) :=
  Function.iterate_succ_apply' _ _ _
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell)
variable {n k : ℕ}
lemma recCell_D (j : ℕ) (hv : validD k (Dseq k n j)) (i : ℕ) : recCell k n j i = Dseq k n j i := by
  unfold recCell; split_ifs with h <;> simp_all
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell)
variable {n k : ℕ}
lemma rec_cells (im : ℤ → ℤ) (p : ℤ) (h : RecMem n k im p) (j : ℕ) (hj : j < Kc k n)
    (hv : validD k (Dseq k n j)) (i : ℕ) (hi : i ≤ 3 * k) : im (recA k p j + i) = Dseq k n j i := by
  rw [h j hj i hi, recCell_D j hv]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell)
variable {n k : ℕ}
open Classical in
lemma szR_eq (im : ℤ → ℤ) (p : ℤ) (h : RecMem n k im p) (j : ℕ) (hj : j < Kc k n) :
    szR k im p j = if validD k (Dseq k n j) then (Dseq k n j 0 : ℤ) else k + 1 := by
  unfold szR
  have := h j hj 0 (by omega); simp only [Nat.cast_zero, add_zero] at this
  rw [this]; unfold recCell; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell)
variable {n k : ℕ}
lemma l1_pos_iff (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D) :
    (∃ r : ℕ, r < D 0 ∧ 0 < D (1 + k + r)) ↔ (pairOf n k D).1 ≠ 0 := by
  have hs := s_le hD
  constructor
  · rintro ⟨r, hr, hpos⟩ h0
    have hlt := site_lt hD r (by omega)
    have := (pairOf_site hD hv r hr ⟨D (1 + r), hlt⟩ rfl).1
    rw [h0] at this
    have hl := l1_lt hD r (by omega)
    have e := congrArg Fin.val this
    simp [L1] at e
    rw [Nat.mod_eq_of_lt hl] at e
    omega
  · intro hne
    by_contra hc
    push_neg at hc
    apply hne
    funext i
    by_cases hex : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hex
      rw [(pairOf_site hD hv r hr i he.symm).1]
      apply Fin.ext
      simp [L1]
      have := hc r hr; omega
    · push_neg at hex
      exact (pairOf_off i hex).1
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell)
variable {n k : ℕ}
lemma idxR_iff (hn : 1 ≤ n) (im : ℤ → ℤ) (p : ℤ) (h : RecMem n k im p) (j : ℕ) (hj : j < Kc k n) :
    idxR k im p j ↔ validD k (Dseq k n j) ∧ (pairOf n k (Dseq k n j)).1 ≠ 0 := by
  classical
  have hD := Dseq_inRange k n hn j
  have hs := s_le hD
  unfold idxR
  rw [szR_eq im p h j hj]
  by_cases hv : validD k (Dseq k n j)
  · rw [if_pos hv, ← l1_pos_iff hn hD hv]
    constructor
    · rintro ⟨-, r, hr, hpos⟩
      refine ⟨hv, r, by exact_mod_cast hr, ?_⟩
      unfold l1R at hpos
      rw [show recA k p j + 1 + k + r = recA k p j + ((1 + k + r : ℕ) : ℤ) by push_cast; ring,
        rec_cells im p h j hj hv _ (by have : r < Dseq k n j 0 := by exact_mod_cast hr
                                       omega)] at hpos
      exact_mod_cast hpos
    · rintro ⟨-, r, hr, hpos⟩
      refine ⟨by exact_mod_cast hs, r, by exact_mod_cast hr, ?_⟩
      unfold l1R
      rw [show recA k p j + 1 + k + r = recA k p j + ((1 + k + r : ℕ) : ℤ) by push_cast; ring,
        rec_cells im p h j hj hv _ (by omega)]
      exact_mod_cast hpos
  · rw [if_neg hv]
    simp only [hv, false_and, iff_false, not_and]
    intro h1; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell)
variable {n k : ℕ}
lemma recSites_of (hn : 1 ≤ n) (im : ℤ → ℤ) (p : ℤ) (h : RecMem n k im p) (j : ℕ) (hj : j < Kc k n)
    (hv : validD k (Dseq k n j)) :
    RecSites k im (recA k p j) (pairOf n k (Dseq k n j)) (siteOf hn (Dseq k n j)) := by
  have hD := Dseq_inRange k n hn j
  have hs := s_le hD
  have hcard := card_pairOf hD hv
  have hsl : ∀ r < Dseq k n j 0, (siteOf hn (Dseq k n j) r : ℕ) = Dseq k n j (1 + r) := fun r hr => by
    simp [siteOf]; exact Nat.mod_eq_of_lt (site_lt hD r (by omega))
  refine ⟨fun r r' hrr' hr' => ?_, ?_, ?_, fun r hr => ?_⟩
  · rw [hcard] at hr'
    rw [Fin.lt_def, hsl r (by omega), hsl r' hr']
    exact site_strict hv hs hrr' hr'
  · rw [hcard, supp_eq hD hv]
    ext i
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, hr⟩, Fin.ext (by simp [sigE, sig, hsl r hr])⟩
    · rintro ⟨⟨r, hr⟩, rfl⟩
      exact ⟨r, hr, Fin.ext (by simp [sigE, sig, hsl r hr])⟩
  · rw [hcard]; have := rec_cells im p h j hj hv 0 (by omega); simpa using this
  · rw [hcard] at hr
    have hl1 := l1_lt hD r (by omega)
    have hl2 := l2_lt hD r (by omega)
    have hps := pairOf_site hD hv r hr (siteOf hn (Dseq k n j) r) (hsl r hr)
    refine ⟨?_, ?_, ?_⟩
    · rw [show recA k p j + 1 + r = recA k p j + ((1 + r : ℕ) : ℤ) by push_cast; ring,
        rec_cells im p h j hj hv _ (by omega), hsl r hr]
    · rw [show recA k p j + 1 + r + k = recA k p j + ((1 + k + r : ℕ) : ℤ) by push_cast; ring,
        rec_cells im p h j hj hv _ (by omega), hps.1]
      simp [L1, Nat.mod_eq_of_lt hl1]
    · rw [show recA k p j + 1 + r + k + k = recA k p j + ((1 + 2 * k + r : ℕ) : ℤ) by push_cast; ring,
        rec_cells im p h j hj hv _ (by omega), hps.2]
      simp [L2, Nat.mod_eq_of_lt hl2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
variable {n k : ℕ}
lemma recIdx_val (hn : 1 ≤ n) (d0 : Idx n k) (jr : ℕ) (h : validD k (Dseq k n jr) ∧ (pairOf n k (Dseq k n jr)).1 ≠ 0) :
    (recIdx hn d0 jr).1 = pairOf n k (Dseq k n jr) := by
  unfold recIdx
  rw [dif_pos ⟨h.2, by rw [card_pairOf (Dseq_inRange k n hn jr) h.1]; exact s_le (Dseq_inRange k n hn jr)⟩]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
variable {n k : ℕ}
lemma lstR_mem_iff (im : ℤ → ℤ) (p i : ℤ) (K jr : ℕ) :
    jr ∈ lstR k im p i K ↔ jr < K ∧ idxR k im p jr ∧ memR k im p jr i := by
  classical
  unfold lstR; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
variable {n k : ℕ}
theorem machTab_at (hn : 1 ≤ n) (d0 : Idx n k) (v0 : MState) (im0 : ℤ → ℤ) (p : ℤ)
    (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (rm : ℤ → ℝ) (NC LB BPJ CB : ℤ) (RO : ℤ → Prop)
    (hR : RecMem n k M0 p) (hR0 : ∀ j < Kc k n, ∀ i ≤ 3 * k, im0 (recA k p j + i) = M0 (recA k p j + i))
    (hN : ∀ j : Fin n, M0 (NC + (j : ℕ)) = Nj v0 j ∧ RO (NC + (j : ℕ)))
    (hB : ∀ j : Fin n, M0 (BPJ + (j : ℕ)) = bpj v0 j ∧ RO (BPJ + (j : ℕ)))
    (hCB : ∀ j : Fin n, M0 (CB + (j : ℕ)) = celj v0 j ∧ RO (CB + (j : ℕ)))
    (hcell : ∀ j : Fin n, ∀ c < ncj v0 j, M0 (celj v0 j + c) = cellval (wj k v0 j) (Nj v0 j) (ncj v0 j) c ∧
      RO (celj v0 j + c))
    (hLB : ∀ j : Fin n, M0 (LB + (j : ℕ)) = Lj v0 j ∧ RO (LB + (j : ℕ)))
    (hpt : ∀ j : Fin n, ∀ u < Nj v0 j, rm (Lj v0 j + u) = ptv k v0 j u ∧ RO (Lj v0 j + u))
    (hlst : ∀ j : Fin n, ∀ u < Nj v0 j, M0 (Lj v0 j + u) = recA k p (jrOf k im0 p (Kc k n) j u))
    (hNl : ∀ j : Fin n, Nj v0 j = (lstR k im0 p j (Kc k n)).length)
    (hrecRO : ∀ jr < Kc k n, ∀ i : ℕ, i ≤ 3 * k + 2 → RO (recA k p jr + i))
    (hval : ∀ jr < Kc k n, validD k (Dseq k n jr) → (pairOf n k (Dseq k n jr)).1 ≠ 0 →
      (rm (recA k p jr + 3 * k + 1) : ℂ) + rm (recA k p jr + 3 * k + 2) * Complex.I = x (recIdx hn d0 jr)) :
    TabsAt (machTab hn d0 v0 im0 p (Kc k n)) x M0 rm NC LB BPJ CB RO := by
  have hR' : RecMem n k im0 p := fun j hj i hi => (hR0 j hj i hi).trans (hR j hj i hi)
  have hent : ∀ (j : Fin n) (u : ℕ) (hu : u < Nj v0 j),
      jrOf k im0 p (Kc k n) j u < Kc k n ∧ validD k (Dseq k n (jrOf k im0 p (Kc k n) j u)) ∧
      (pairOf n k (Dseq k n (jrOf k im0 p (Kc k n) j u))).1 ≠ 0 := by
    intro j u hu
    rw [hNl] at hu
    have hm : jrOf k im0 p (Kc k n) j u ∈ lstR k im0 p j (Kc k n) := by
      unfold jrOf; rw [List.getD_eq_getElem _ _ hu]; exact List.getElem_mem hu
    obtain ⟨h1, h2, -⟩ := (lstR_mem_iff im0 p j _ _).1 hm
    obtain ⟨hv, hp1⟩ := (idxR_iff hn im0 p hR' _ h1).1 h2
    exact ⟨h1, hv, hp1⟩
  refine ⟨fun j => ⟨?_, (hN j).2⟩, fun j => ⟨?_, (hB j).2⟩, fun j => (hCB j).2, fun j c hc => ?_, fun j => (hLB j).2,
    fun j u hu => ?_, fun j u hu => ?_⟩
  · rw [(hN j).1]; rfl
  · rw [(hB j).1]; rfl
  · have hc' : c < ncj v0 j := by
      simp only [machTab] at hc; unfold ncj; rw [pow_add] at hc; omega
    rw [(hCB j).1, (hcell j c hc').1]
    refine ⟨?_, (hcell j c hc').2⟩
    simp only [machTab, cellval]
    split_ifs <;> rfl
  · have hu' : u < Nj v0 j := hu
    rw [(hLB j).1]
    refine ⟨?_, (hpt j u hu').2⟩
    rw [(hpt j u hu').1]
    have hcnt : U.cellCnt (machTab hn d0 v0 im0 p (Kc k n)) j u = ccnt (wj k v0 j) (Nj v0 j) (ncj v0 j) u := by
      unfold U.cellCnt ccnt
      have hb : (machTab hn d0 v0 im0 p (Kc k n)).Bp j = bpj v0 j := rfl
      rw [hb, show 2 ^ (bpj v0 j + 3) = ncj v0 j by unfold ncj; rw [pow_add]; ring]
      congr 1
      apply Finset.filter_congr
      intro c _
      simp only [machTab]
      split_ifs with h1
      · simp
      · simp only [reduceCtorEq, false_iff]; intro e; rw [e] at h1; exact h1 hu'
    unfold U.pTerm
    rw [hcnt]
    have hN' : (machTab hn d0 v0 im0 p (Kc k n)).N j = Nj v0 j := rfl
    have hb' : (machTab hn d0 v0 im0 p (Kc k n)).Bp j = bpj v0 j := rfl
    rw [hN', hb', if_pos hu']
    unfold ptv ncj
    push_cast
    rw [show (2 : ℝ) ^ (bpj v0 j + 3) = 8 * 2 ^ bpj v0 j by rw [pow_add]; norm_num; ring]
    ring
  · simp only [machTab] at hu ⊢
    obtain ⟨h1, hv, hp1⟩ := hent j u hu
    rw [(hLB j).1, hlst j u hu]
    refine ⟨?_, fun i hi => hrecRO _ h1 i hi⟩
    obtain ⟨g1, g2, g3, g4⟩ := recSites_of hn M0 p hR _ h1 hv
    refine ⟨siteOf hn (Dseq k n (jrOf k im0 p (Kc k n) j u)), ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rw [recIdx_val hn d0 _ ⟨hv, hp1⟩]
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact hval _ h1 hv hp1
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (d0 : Idx n k) (v0 : MState) (im0 : ℤ → ℤ) (p : ℤ)
    (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (rm : ℤ → ℝ) (NC LB BPJ CB : ℤ) (RO : ℤ → Prop)
    (hR : RecMem n k M0 p) (hR0 : ∀ j < Kc k n, ∀ i ≤ 3 * k, im0 (recA k p j + i) = M0 (recA k p j + i))
    (hN : ∀ j : Fin n, M0 (NC + (j : ℕ)) = Nj v0 j ∧ RO (NC + (j : ℕ)))
    (hB : ∀ j : Fin n, M0 (BPJ + (j : ℕ)) = bpj v0 j ∧ RO (BPJ + (j : ℕ)))
    (hCB : ∀ j : Fin n, M0 (CB + (j : ℕ)) = celj v0 j ∧ RO (CB + (j : ℕ)))
    (hcell : ∀ j : Fin n, ∀ c < ncj v0 j, M0 (celj v0 j + c) = cellval (wj k v0 j) (Nj v0 j) (ncj v0 j) c ∧
      RO (celj v0 j + c))
    (hLB : ∀ j : Fin n, M0 (LB + (j : ℕ)) = Lj v0 j ∧ RO (LB + (j : ℕ)))
    (hpt : ∀ j : Fin n, ∀ u < Nj v0 j, rm (Lj v0 j + u) = ptv k v0 j u ∧ RO (Lj v0 j + u))
    (hlst : ∀ j : Fin n, ∀ u < Nj v0 j, M0 (Lj v0 j + u) = recA k p (jrOf k im0 p (Kc k n) j u))
    (hNl : ∀ j : Fin n, Nj v0 j = (lstR k im0 p j (Kc k n)).length)
    (hrecRO : ∀ jr < Kc k n, ∀ i : ℕ, i ≤ 3 * k + 2 → RO (recA k p jr + i))
    (hval : ∀ jr < Kc k n, validD k (Dseq k n jr) → (pairOf n k (Dseq k n jr)).1 ≠ 0 →
      (rm (recA k p jr + 3 * k + 1) : ℂ) + rm (recA k p jr + 3 * k + 2) * Complex.I = x (recIdx hn d0 jr)),
    TabsAt (machTab hn d0 v0 im0 p (Kc k n)) x M0 rm NC LB BPJ CB RO :=
  @LindbladStructLearn.Mach.B.machTab_at
end LindbladStructLearn.Mach.B
