-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.RE_after
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:04.077302+00:00
-- url     : https://prove2.me/submissions/69f11e27-2d17-4b7e-9951-8a9e7f36a664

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
import Theorems.hex_ab.hex_af.Thm_LindbladStructLearn_Mach_B_RE_run
import Theorems.hex_19.hex_d9.Thm_LindbladStructLearn_Mach_B_tabsAt_post
import Theorems.hex_7b.hex_2a.Thm_LindbladStructLearn_Mach_B_havoid_post
import Theorems.hex_21.hex_8e.Thm_LindbladStructLearn_Mach_B_machTab_ok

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
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma cumL_succ (l : ℕ) : cumL ml (l + 1) = cumL ml l + ml (l + 1) := by
  unfold cumL; rw [Finset.sum_range_succ]
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma cumL_ge (hml : ∀ l, 1 ≤ ml l) (l : ℕ) : l ≤ cumL ml l := by
  induction l with
  | zero => simp [cumL]
  | succ l ih => rw [cumL_succ]; have := hml (l + 1); omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma cumL_mono {a b : ℕ} (h : a ≤ b) : cumL ml a ≤ cumL ml b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma lv_spec (hml : ∀ l, 1 ≤ ml l) (g : ℕ) : cumL ml (lv ml g) ≤ g ∧ g < cumL ml (lv ml g + 1) := by
  classical
  constructor
  · exact Nat.findGreatest_spec (P := fun l => cumL ml l ≤ g) (Nat.zero_le g) (by simp [cumL])
  · by_contra hc
    push_neg at hc
    have hle : lv ml g ≤ g := Nat.findGreatest_le g
    by_cases h1 : lv ml g + 1 ≤ g
    · exact Nat.findGreatest_is_greatest (P := fun l => cumL ml l ≤ g) (Nat.lt_succ_self _) h1 hc
    · have := cumL_ge ml hml (lv ml g + 1); omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma lv_eq (hml : ∀ l, 1 ≤ ml l) (l i : ℕ) (hi : i < ml (l + 1)) : lv ml (cumL ml l + i) = l := by
  obtain ⟨h1, h2⟩ := lv_spec ml hml (cumL ml l + i)
  rw [cumL_succ] at h2
  rcases lt_trichotomy (lv ml (cumL ml l + i)) l with h | h | h
  · have := cumL_mono ml (show lv ml (cumL ml l + i) + 1 ≤ l by omega)
    rw [cumL_succ] at this; omega
  · exact h
  · have := cumL_mono ml (show l + 1 ≤ lv ml (cumL ml l + i) by omega)
    rw [cumL_succ] at this; omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma ix_eq (hml : ∀ l, 1 ≤ ml l) (l i : ℕ) (hi : i < ml (l + 1)) : ix ml (cumL ml l + i) = i := by
  unfold ix; rw [lv_eq ml hml l i hi]; omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma ix_lt (hml : ∀ l, 1 ≤ ml l) (g : ℕ) : ix ml g < ml (lv ml g + 1) := by
  have := lv_spec ml hml g; rw [cumL_succ] at this; unfold ix; omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma g_eq (g : ℕ) (hml : ∀ l, 1 ≤ ml l) : g = cumL ml (lv ml g) + ix ml g := by
  have := (lv_spec ml hml g).1; unfold ix; omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.Flat
open scoped BigOperators
variable (ml : ℕ → ℕ)
lemma lv_lt (hml : ∀ l, 1 ≤ ml l) (L g : ℕ) (hg : g < cumL ml L) : lv ml g < L := by
  by_contra h; push_neg at h
  have := cumL_mono ml h
  have := (lv_spec ml hml g).1
  omega
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma coinStep_facts (t : MState) (c : ℤ) :
    let u := coinStep t c
    u.intMem = Function.update t.intMem (t.core.ptrs 132) c ∧ u.core.mem = t.core.mem ∧
    u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
    (∀ q, q ≠ 130 → q ≠ 132 → q ≠ 138 → u.core.ptrs q = t.core.ptrs q) ∧
    u.core.ptrs 130 = t.core.ptrs 130 + 1 ∧ u.core.ptrs 132 = t.core.ptrs 132 + 1 := by
  intro u
  refine ⟨?_, ?_, ?_, ?_, ?_, fun q h1 h2 h3 => ?_, ?_, ?_⟩ <;>
    simp [u, coinStep, cset, Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma bitAt_tail {r : ℕ} (b : Fin (r + 1) → Fin 2) (i : ℤ) (hi : 0 ≤ i) :
    bitAt (Fin.tail b) i = bitAt b (i + 1) := by
  unfold bitAt
  by_cases h : 0 ≤ i ∧ i < r
  · rw [dif_pos h, dif_pos (by push_cast; omega)]
    simp only [Fin.tail]
    congr 3; apply Fin.ext; simp; omega
  · rw [dif_neg h, dif_neg (by push_cast; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma bitAt_zero {r : ℕ} (b : Fin (r + 1) → Fin 2) : bitAt b 0 = ((b 0 : ℕ) : ℤ) := by
  unfold bitAt; rw [dif_pos ⟨le_rfl, by exact_mod_cast Nat.succ_pos r⟩]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma bitAt_bin {r : ℕ} (b : Fin r → Fin 2) (i : ℤ) : bitAt b i = 0 ∨ bitAt b i = 1 := by
  unfold bitAt
  split_ifs with h
  · generalize b ⟨i.toNat, by omega⟩ = c
    fin_cases c <;> simp
  · left; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- after `r` coin iterations: the bits are written from `p132`, nothing else changes -/
lemma coinRun_facts : ∀ (r : ℕ) (t : MState) (b : Fin r → Fin 2),
    let u := coinRun r t b
    (∀ z, u.intMem z = if t.core.ptrs 132 ≤ z ∧ z < t.core.ptrs 132 + r then bitAt b (z - t.core.ptrs 132)
      else t.intMem z) ∧
    u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
    (∀ q, q ≠ 130 → q ≠ 132 → q ≠ 138 → u.core.ptrs q = t.core.ptrs q) ∧
    u.core.ptrs 130 = t.core.ptrs 130 + r ∧ u.core.ptrs 132 = t.core.ptrs 132 + r := by
  intro r
  induction r with
  | zero =>
    intro t b u
    refine ⟨fun z => ?_, rfl, rfl, rfl, rfl, fun q _ _ _ => rfl, by simp [u, coinRun], by simp [u, coinRun]⟩
    simp only [u, coinRun]; rw [if_neg (by omega)]
  | succ r ih =>
    intro t b u
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := coinStep_facts t ((b 0 : ℕ) : ℤ)
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := ih (coinStep t ((b 0 : ℕ) : ℤ)) (Fin.tail b)
    have hu : u = coinRun r (coinStep t ((b 0 : ℕ) : ℤ)) (Fin.tail b) := rfl
    rw [hu]
    refine ⟨fun z => ?_, by rw [i2, a2], by rw [i3, a3], by rw [i4, a4], by rw [i5, a5],
      fun q h1 h2 h3 => by rw [i6 q h1 h2 h3, a6 q h1 h2 h3], by rw [i7, a7]; push_cast; ring,
      by rw [i8, a8]; push_cast; ring⟩
    rw [i1 z, a8, a1]
    by_cases hz : t.core.ptrs 132 + 1 ≤ z ∧ z < t.core.ptrs 132 + 1 + r
    · rw [if_pos hz, if_pos (by push_cast; omega), bitAt_tail b _ (by omega)]
      congr 1; ring
    · rw [if_neg hz]
      by_cases h0 : z = t.core.ptrs 132
      · rw [h0, Function.update_self, if_pos (by push_cast; omega), sub_self, bitAt_zero]
      · rw [Function.update_of_ne h0, if_neg (by push_cast; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
lemma szL_eq_bbits (n k BG BG' ℓ : ℕ) : szL n k (BG + BG' + 3) ℓ = bbits n k BG BG' ℓ := by
  unfold szL bbits bitOff
  congr 1
  refine Finset.sum_congr rfl (fun s _ => ?_)
  ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
lemma GLs_eq (n k BG BG' : ℕ) (ml : ℕ → ℕ) (Γ : ℕ) :
    GLs n k (BG + BG' + 3) ml Γ = ∑ l ∈ Finset.range Γ, ml (l + 1) * bbits n k BG BG' (l + 1) := by
  unfold GLs; simp_rw [szL_eq_bbits]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
lemma lay_G {n k K : ℕ} {P : RParams} {h : 0 < P.teta} {s y v0 : MState} (L : Lay n k K P h s y v0) :
    y.core.ptrs 113 = Gbits n k P h v0 := by
  rw [L.q113, show 2 * maxbp v0 n + 6 = (maxbp v0 n + 3) + maxbp v0 n + 3 by ring, GLs_eq]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat
variable (n k BG BG' : ℕ) (ml : ℕ → ℕ) (B0 b0 : ℤ)
lemma bAddr_succ (hml : ∀ l, 1 ≤ ml l) (g : ℕ) :
    bAddr n k BG BG' ml B0 (g + 1) = bAddr n k BG BG' ml B0 g + bsz n k BG BG' (lv ml g + 1) := by
  have hg := g_eq ml g hml
  have hlt := ix_lt ml hml g
  by_cases hc : ix ml g + 1 < ml (lv ml g + 1)
  · have e : g + 1 = cumL ml (lv ml g) + (ix ml g + 1) := by omega
    unfold bAddr
    rw [e, lv_eq ml hml _ _ hc, ix_eq ml hml _ _ hc]
    push_cast; ring
  · have e : g + 1 = cumL ml (lv ml g + 1) + 0 := by rw [cumL_succ]; omega
    have h0 : 0 < ml (lv ml g + 1 + 1) := hml _
    unfold bAddr
    rw [e, lv_eq ml hml _ 0 h0, ix_eq ml hml _ 0 h0, blkBase_succ]
    have : ix ml g + 1 = ml (lv ml g + 1) := by omega
    push_cast
    rw [show ((ml (lv ml g + 1) : ℕ) : ℤ) = (ix ml g : ℤ) + 1 by rw [← this]; push_cast; ring]
    ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat
variable (n k BG BG' : ℕ) (ml : ℕ → ℕ) (B0 b0 : ℤ)
lemma bAddr_cum (hml : ∀ l, 1 ≤ ml l) (L : ℕ) : bAddr n k BG BG' ml B0 (cumL ml L) = blkBase n k BG BG' ml B0 L := by
  have h0 : 0 < ml (L + 1) := hml _
  have e : cumL ml L = cumL ml L + 0 := by ring
  unfold bAddr; rw [e, lv_eq ml hml L 0 h0, ix_eq ml hml L 0 h0]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat
variable (n k BG BG' : ℕ) (ml : ℕ → ℕ) (B0 b0 : ℤ)
lemma bBit_end (hml : ∀ l, 1 ≤ ml l) (L g : ℕ) (hg : g < cumL ml L) :
    bBit n k BG BG' ml b0 g + bbits n k BG BG' (lv ml g + 1) ≤ bitBase n k BG BG' ml b0 L := by
  have hlv := lv_lt ml hml L g hg
  have hlt := ix_lt ml hml g
  have hm := bitBase_mono n k BG BG' ml b0 (show lv ml g + 1 ≤ L by omega)
  rw [bitBase_succ] at hm
  unfold bBit
  have : ((ix ml g : ℤ) + 1) * bbits n k BG BG' (lv ml g + 1) ≤ (ml (lv ml g + 1) : ℤ) * bbits n k BG BG' (lv ml g + 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by positivity)
  push_cast at hm ⊢
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat
lemma blkBase_ge (n k BG BG' : ℕ) (ml : ℕ → ℕ) (B0 : ℤ) (L : ℕ) : B0 ≤ blkBase n k BG BG' ml B0 L := by
  unfold blkBase; have : (0 : ℤ) ≤ ∑ l ∈ Finset.range L, ((ml (l + 1) * bsz n k BG BG' (l + 1) : ℕ) : ℤ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat
lemma bitBase_ge (n k BG BG' : ℕ) (ml : ℕ → ℕ) (b0 : ℤ) (L : ℕ) : b0 ≤ bitBase n k BG BG' ml b0 L := by
  unfold bitBase; have : (0 : ℤ) ≤ ∑ l ∈ Finset.range L, ((ml (l + 1) * bbits n k BG BG' (l + 1) : ℕ) : ℤ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat
theorem blkOK_of (n k BG BG' Γ : ℕ) (ml : ℕ → ℕ) (hml : ∀ l, 1 ≤ ml l) (fl : ℕ → ℝ) (B0 b0 st0' : ℤ)
    (M0 xi : ℤ → ℤ) (rm : ℤ → ℝ) (cap : ℕ) (A72 A133 : ℤ)
    (hblk : ∀ l < Γ, ∀ i < ml (l + 1), BlockAt M0 rm xi n k BG BG' (l + 1) (fl (l + 1))
      (blkBase n k BG BG' ml B0 l + i * bsz n k BG BG' (l + 1)) (bitBase n k BG BG' ml b0 l + i * bbits n k BG BG' (l + 1)))
    (hbits : ∀ w, b0 ≤ w → w < bitBase n k BG BG' ml b0 Γ → xi w = 0 ∨ xi w = 1)
    (hST : ∀ s < Γ, M0 (st0' + 2 * s) = bsv k s ∧ ROr A72 A133 n cap (st0' + 2 * s))
    (hRO : ∀ w, B0 ≤ w → ROr A72 A133 n cap w) (hcap : k + k * Γ ≤ cap) :
    ∀ g < cumL ml Γ, BlkOK n k M0 rm cap A72 A133 BG BG' st0' xi (bAddr n k BG BG' ml B0 g) (lv ml g + 1)
      (fl (lv ml g + 1)) (rhoOf n xi (bBit n k BG BG' ml b0 g)) (bBit n k BG BG' ml b0 g + 2 * n) := by
  intro g hg
  have hlv := lv_lt ml hml Γ g hg
  have hix := ix_lt ml hml g
  have hB := hblk (lv ml g) hlv (ix ml g) hix
  have hend := bBit_end n k BG BG' ml b0 hml Γ g hg
  have hstart : b0 ≤ bBit n k BG BG' ml b0 g := by
    have h1 := bitBase_ge n k BG BG' ml b0 (lv ml g)
    have h2 : (0 : ℤ) ≤ (ix ml g : ℤ) * bbits n k BG BG' (lv ml g + 1) := by positivity
    unfold bBit; linarith
  refine ⟨hB.1, hB.2.1, fun j => ?_, fun i hi => hRO _ ?_, fun s hs => ?_, fun s hs => hST s (by omega), ?_⟩
  · unfold bAddr
    rw [hB.2.2.1 j (j.isLt)]
    have hbb : 2 * n ≤ bbits n k BG BG' (lv ml g + 1) := by unfold bbits; omega
    have hj := j.isLt
    have e1 := hbits (bBit n k BG BG' ml b0 g + 2 * (j : ℕ)) (by omega) (by push_cast at hend ⊢; omega)
    have e2 := hbits (bBit n k BG BG' ml b0 g + 2 * (j : ℕ) + 1) (by omega) (by push_cast at hend ⊢; omega)
    simp only [rhoOf]
    unfold bBit at e1 e2 ⊢
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] <;> norm_num
  · have := blkBase_ge n k BG BG' ml B0 (lv ml g)
    unfold bAddr; have : (0 : ℤ) ≤ ix ml g * bsz n k BG BG' (lv ml g + 1) := by positivity
    omega
  · exact hB.2.2.2 s hs
  · have : k * (lv ml g + 1) ≤ k * Γ := Nat.mul_le_mul_left k (by omega)
    omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
variable {n k : ℕ}
lemma mlev_pos (P : RParams) (hm : 0 < P.m) (l : ℕ) : 1 ≤ mlev P.m l := by
  unfold mlev
  have : 0 < P.m * (3 / 4) ^ l := by positivity
  exact Nat.one_le_iff_ne_zero.2 (by
    intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma fix133_fin (s : MState) :
    let t := fix133.fin s
    t.intMem = s.intMem ∧ t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧ t.output = s.output ∧
    t.durations = s.durations ∧ (∀ q, q ≠ 133 → t.core.ptrs q = s.core.ptrs q) ∧
    t.core.ptrs 133 = s.core.ptrs 76 + 3 * s.core.ptrs 101 + 2 ∧ fix133.steps s = 5 := by
  intro t
  simp only [t, fix133]
  simp only [LindbladStructLearn.Mach.Stmt2.fin, LindbladStructLearn.Mach.Stmt2.steps, LindbladStructLearn.Mach.B.sq,   LindbladStructLearn.Mach.B.ps, LindbladStructLearn.Mach.B.pcp, LindbladStructLearn.Mach.B.pin,   LindbladStructLearn.Mach.B.pde, LindbladStructLearn.Mach.B.pad, LindbladStructLearn.Mach.B.psb,   LindbladStructLearn.Mach.B.ild, LindbladStructLearn.Mach.B.ist, LindbladStructLearn.Mach.B.rld,   LindbladStructLearn.Mach.B.rst, LindbladStructLearn.Mach.B.rcn, LindbladStructLearn.Mach.B.rad,   LindbladStructLearn.Mach.B.rsu, LindbladStructLearn.Mach.B.rmu, LindbladStructLearn.Mach.B.rdi,   LindbladStructLearn.Mach.B.skp, LindbladStructLearn.Mach.B.p2r,   LindbladStructLearn.Mach.ains_pset, LindbladStructLearn.Mach.ains_pcopy, LindbladStructLearn.Mach.ains_pinc,   LindbladStructLearn.Mach.ains_pdec, LindbladStructLearn.Mach.ains_padd, LindbladStructLearn.Mach.ains_psub,   LindbladStructLearn.Mach.ains_iload, LindbladStructLearn.Mach.ains_istore, LindbladStructLearn.Mach.ains_load,   LindbladStructLearn.Mach.ains_store, LindbladStructLearn.Mach.ains_const, LindbladStructLearn.Mach.ains_add,   LindbladStructLearn.Mach.ains_sub, LindbladStructLearn.Mach.ains_mul, LindbladStructLearn.Mach.ains_div,   LindbladStructLearn.Mach.ains_p2r, LindbladStructLearn.Mach.tick_eq, Function.update_apply, ↓reduceIte,   Nat.reduceEqDiff]
  refine ⟨by trivial, by trivial, by trivial, by trivial, by trivial, fun q hq => ?_, ?_, by trivial⟩
  · simp [Function.update_apply, hq]
  · ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
lemma bitBase_G (n k : ℕ) (P : RParams) (h : 0 < P.teta) (v0 : MState) (b0 : ℤ) :
    bitBase n k (maxbp v0 n + 3) (maxbp v0 n) (mlev P.m) b0 (P.Gam h) = b0 + Gbits n k P h v0 := by
  unfold bitBase Gbits; push_cast; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
variable {n k : ℕ}
open Classical in
set_option maxHeartbeats 64000000 in
theorem RE_after (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (x : Idx n k → ℂ) {P : RParams} {h : 0 < P.teta}
    (hm : 0 < P.m) {s y v0 : MState} (L : Lay n k (Kc k n) P h s y v0)
    (hR : RecMem n k s.intMem (s.core.ptrs 12)) (hTab : Tab s.intMem) (hp36 : 36 ≤ s.core.ptrs 12)
    (hX : ∀ jr < Kc k n, validD k (Dseq k n jr) → (pairOf n k (Dseq k n jr)).1 ≠ 0 →
      (s.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 1) : ℂ) +
        s.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 2) * Complex.I = x (recIdx hn d0 jr))
    (b : Fin (Gbits n k P h v0) → Fin 2) (sT : MState)
    (hsT : rd3Inv n k (maxbp v0 n + 3) (maxbp v0 n) (mlev P.m) (flev P.t P.m)
      (rd3Start (afterCoins y (Gbits n k P h v0) b)) (P.Gam h) sT) :
    Runs RE (fix133.fin (tick sT)) (fun t => t.core.mem = memUpd sT.core.mem
        (fun j => if idxR k s.intMem (s.core.ptrs 12) j then 1 else 0)
        (fun j => s.core.ptrs 12 + 1 + j * (3 * k + 3))
        (roundV hn d0 x P h s v0 (afterCoins y (Gbits n k P h v0) b).intMem) (Kc k n) ∧
      t.output = sT.output ∧ t.durations = sT.durations ∧
      (∀ p, p < 160 → p ≠ 133 → t.core.ptrs p = sT.core.ptrs p) ∧
      (∀ q, q < 30 ∨ (36 < q ∧ q < 80) ∨ 99 < q → t.core.regs q = sT.core.regs q) ∧
      (∀ z, ROr (v0.core.ptrs 72) (celj v0 n + 3 * (P.Gam h) + 2) n (k * ((P.Gam h) + 1) + 1) z →
        t.intMem z = sT.intMem z))
      (RECost k (cumL (mlev P.m) (P.Gam h)) (Kc k n) (fun g => lv (mlev P.m) g + 1)) := by
  set Γ := P.Gam h with hΓ
  set ml := mlev P.m with hml
  set F := celj v0 n with hF
  set BG := maxbp v0 n + 3 with hBG
  set BG' := maxbp v0 n with hBG'
  set cap := k * (Γ + 1) + 1 with hcap
  set LLb := F + 3 * Γ + 2 with hLLb
  set BB := LLb + k * (Γ + 1) + 1 with hBB
  set z := afterCoins y (Gbits n k P h v0) b with hz
  set x3 := rd3Start z with hx3
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := coinRun_facts (Gbits n k P h v0) y b
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hsT
  have hmlp : ∀ l, 1 ≤ ml l := mlev_pos P hm
  -- frames
  have zp : ∀ q, q ≠ 130 → q ≠ 132 → q ≠ 138 → z.core.ptrs q = y.core.ptrs q := fun q a1 a2 a3 => c6 q a1 a2 a3
  have x3p : ∀ q, q ≠ 132 → q ≠ 121 → q ≠ 159 → q ≠ 156 → q ≠ 122 → x3.core.ptrs q = z.core.ptrs q := by
    intro q a1 a2 a3 a4 a5; simp [x3, rd3Start, Function.update_apply, a1, a2, a3, a4, a5]
  have yq : ∀ q, q < 121 → q ≠ 130 → q ≠ 132 → q ≠ 138 → (tick sT).core.ptrs q = y.core.ptrs q :=
    fun q a1 a2 a3 a4 => by
    show sT.core.ptrs q = _
    rw [r4 q (by omega), x3p q (by omega) (by omega) (by omega) (by omega) (by omega), zp q a2 a3 a4]
  have y132 : y.core.ptrs 132 = BB := by rw [L.q132, hBB, hLLb, hF, hΓ]
  have y137 : y.core.ptrs 137 = BB := by rw [L.q137, hBB, hLLb, hF, hΓ]
  have y113 := lay_G L
  have x3_121 : x3.core.ptrs 121 = BB + (Gbits n k P h v0 : ℤ) := by
    simp [x3, rd3Start, Function.update_apply]
    rw [zp 137 (by omega) (by omega) (by omega), zp 113 (by omega) (by omega) (by omega), y137, y113]
  have x3_132 : x3.core.ptrs 132 = BB := by
    simp [x3, rd3Start, Function.update_apply]; rw [zp 137 (by omega) (by omega) (by omega), y137]
  have x3_156 : x3.core.ptrs 156 = F + Γ + 1 := by
    simp [x3, rd3Start, Function.update_apply]
    rw [zp 76 (by omega) (by omega) (by omega), zp 101 (by omega) (by omega) (by omega), L.q76, L.q101]
  have x3_159 : x3.core.ptrs 159 = BB + (Gbits n k P h v0 : ℤ) := by
    simp [x3, rd3Start, Function.update_apply]
    rw [zp 137 (by omega) (by omega) (by omega), zp 113 (by omega) (by omega) (by omega), y137, y113]
  have x3i : x3.intMem = z.intMem := by simp [x3, rd3Start]
  have x3m : x3.core.mem = z.core.mem := by simp [x3, rd3Start]
  have zi : ∀ w, w < BB → z.intMem w = y.intMem w := fun w hw => by
    show (coinRun (Gbits n k P h v0) y b).intMem w = _; rw [c1 w, if_neg (by omega)]
  have zbits : ∀ w, BB ≤ w → w < BB + (Gbits n k P h v0 : ℤ) → z.intMem w = 0 ∨ z.intMem w = 1 := fun w h1 h2 => by
    show (coinRun (Gbits n k P h v0) y b).intMem w = _ ∨ (coinRun (Gbits n k P h v0) y b).intMem w = _
    rw [c1 w, if_pos (by omega)]; exact bitAt_bin b _
  have hGpos : (0 : ℤ) ≤ (Gbits n k P h v0 : ℤ) := by positivity
  have sTi : ∀ w, w < BB → sT.intMem w = y.intMem w := fun w hw => by
    rw [r9 w (Or.inl (by rw [x3_121]; omega)), x3i, zi w hw]
  have sTm : ∀ w, w < BB → sT.core.mem w = y.core.mem w := fun w hw => by
    rw [r10 w (by rw [x3_121]; omega), x3m]; exact congrFun c2 w
  -- the state after `fix133`
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -⟩ := fix133_fin (tick sT)
  set y4 := fix133.fin (tick sT) with hy4
  have y4q : ∀ q, q < 121 → q ≠ 130 → q ≠ 132 → q ≠ 138 → q ≠ 133 → y4.core.ptrs q = y.core.ptrs q :=
    fun q a1 a2 a3 a4 a5 => by rw [f6 q a5]; exact yq q a1 a2 a3 a4
  have y4_133 : y4.core.ptrs 133 = LLb := by
    rw [f7]; show sT.core.ptrs 76 + 3 * sT.core.ptrs 101 + 2 = _
    rw [r4 76 (by omega), r4 101 (by omega), x3p 76 (by omega) (by omega) (by omega) (by omega) (by omega),
      x3p 101 (by omega) (by omega) (by omega) (by omega) (by omega), zp 76 (by omega) (by omega) (by omega),
      zp 101 (by omega) (by omega) (by omega), L.q76, L.q101]
  have y4i : y4.intMem = sT.intMem := f1
  have y4m : y4.core.mem = sT.core.mem := f2
  -- layout numbers
  have v52 := L.v52; have v53 := L.v53; have v70 := L.v70; have v71 := L.v71; have v72 := L.v72
  have v73 := L.v73; have v54 := L.v54; have v77 := L.v77; have v76 := L.v76
  have hnK : (0 : ℤ) ≤ n * Kc k n := by positivity
  have hKk : (0 : ℤ) ≤ (Kc k n : ℤ) * (3 * k + 3) := by positivity
  have hF0 : v0.core.ptrs 76 ≤ F := by
    have := celj_mono v0 (Nat.zero_le n); simpa [celj, hF] using this
  have hE0 : recA k (s.core.ptrs 12) (Kc k n) = (s.core.ptrs 12) + 1 + (Kc k n : ℤ) * (3 * k + 3) := by unfold recA; ring
  have hLLB : LLb < BB := by
    rw [hBB]; have : (0 : ℤ) ≤ (k : ℤ) * ((Γ + 1 : ℕ) : ℤ) := by positivity
    push_cast at this ⊢; linarith
  have hFL : F < LLb := by rw [hLLb]; omega
  have hFlo : v0.core.ptrs 54 + 2 * (n * (Kc k n)) ≤ F := by rw [v76] at hF0; linarith
  -- everything below `BB` is as after `RPre`
  have hRM : RecMem n k sT.intMem (s.core.ptrs 12) := fun j hj i hi => by
    have hlt : recA k (s.core.ptrs 12) j + i < recA k (s.core.ptrs 12) (Kc k n) := by
      unfold recA
      have : ((j : ℤ) + 1) * (3 * k + 3) ≤ (Kc k n : ℤ) * (3 * k + 3) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      push_cast; linarith
    rw [sTi _ (by omega), L.low _ hlt]; exact hR j hj i hi
  have hTA := tabsAt_post hn d0 x L hR hX hp36 sT.intMem sT.core.mem BB (by omega) sTi sTm
  have hRM : RecMem n k sT.intMem (s.core.ptrs 12) := fun j hj i hi => by
    have hlt : recA k (s.core.ptrs 12) j + i < recA k (s.core.ptrs 12) (Kc k n) := by
      unfold recA
      have : ((j : ℤ) + 1) * (3 * k + 3) ≤ (Kc k n : ℤ) * (3 * k + 3) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      push_cast; linarith
    rw [sTi _ (by omega), L.low _ hlt]; exact hR j hj i hi
  have hA72 : (36 : ℤ) ≤ v0.core.ptrs 72 := by rw [v72, v52, hE0]; omega
  have y4_0 : y4.core.ptrs 0 = n := by rw [y4q 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q0
  have hSC : SCtx0 n k (v0.core.ptrs 52) (v0.core.ptrs 53) (v0.core.ptrs 70) (v0.core.ptrs 71) (v0.core.ptrs 72) LLb
      BG BG' y4 := {
    tab := fun a c => by
      have ha := a.isLt; have hc := c.isLt
      rw [y4i, sTi _ (by omega), sTi _ (by omega), L.low _ (by unfold recA; omega), L.low _ (by unfold recA; omega)]
      exact hTab a c
    p46 := by rw [y4q 46 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q46
    p47 := by rw [y4q 47 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q47
    p11 := by rw [y4q 11 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q11
    p10 := by rw [y4q 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q10
    p45 := by rw [y4q 45 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q45
    p52 := by rw [y4q 52 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q52
    p53 := by rw [y4q 53 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q53
    p70 := by rw [y4q 70 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q70
    p71 := by rw [y4q 71 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q71
    p72 := by rw [y4q 72 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q72
    p73 := by rw [y4q 73 (by omega) (by omega) (by omega) (by omega) (by omega), L.q73, v73, v72]; ring
    p133 := y4_133
    p79 := by rw [y4q 79 (by omega) (by omega) (by omega) (by omega) (by omega), L.q79, hBG]; push_cast; ring
    p78 := by rw [y4q 78 (by omega) (by omega) (by omega) (by omega) (by omega), L.q78]
    p43 := by rw [y4q 43 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q43
    p18 := by rw [y4q 18 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q18 }
  have hBBc : BB = LLb + cap := by rw [hBB, hcap]; push_cast; ring
  have hE0lt : recA k (s.core.ptrs 12) (Kc k n) < v0.core.ptrs 72 := by rw [v72, v52]; omega
  have hrecb : ∀ j < Kc k n, ∀ i : ℕ, i ≤ 3 * k + 2 → recA k (s.core.ptrs 12) j + i < recA k (s.core.ptrs 12) (Kc k n) := by
    intro j hj i hi
    have : ((j : ℤ) + 1) * (3 * k + 3) ≤ (Kc k n : ℤ) * (3 * k + 3) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    have hi' : (i : ℤ) ≤ 3 * k + 2 := by exact_mod_cast hi
    unfold recA; push_cast; linarith
  have hclean : ∀ i : Fin n, y4.intMem (v0.core.ptrs 72 + (i : ℕ)) = 0 ∧ y4.intMem (v0.core.ptrs 72 + n + (i : ℕ)) = 0 := by
    intro i
    have := L.qa i i.isLt
    rw [y4i, sTi _ (by omega), sTi _ (by omega), show v0.core.ptrs 72 + n + (i : ℕ) = v0.core.ptrs 73 + (i : ℕ) by
      rw [v73, v72]; ring]
    exact this
  have h12 : y4.core.ptrs 12 = s.core.ptrs 12 := by
    rw [y4q 12 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q12
  have h50 : y4.core.ptrs 50 = recA k (s.core.ptrs 12) (Kc k n) := by
    rw [y4q 50 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q50
  have h14 : y4.core.ptrs 14 = Kc k n := by
    rw [y4q 14 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact L.q14
  have h156 : y4.core.ptrs 156 = F + Γ + 1 := by
    rw [f6 156 (by omega)]; show sT.core.ptrs 156 = _; rw [r4 156 (by omega), x3_156]
  have h159 : y4.core.ptrs 159 = bAddr n k BG BG' ml (BB + (Gbits n k P h v0 : ℤ)) 0 := by
    rw [f6 159 (by omega)]; show sT.core.ptrs 159 = _; rw [r4 159 (by omega), x3_159]
    have := bAddr_cum n k BG BG' ml (BB + (Gbits n k P h v0 : ℤ)) hmlp 0
    simp only [cumL, Finset.range_zero, Finset.sum_empty] at this
    rw [this]; simp [blkBase]
  have h121 : y4.core.ptrs 121 = bAddr n k BG BG' ml (BB + (Gbits n k P h v0 : ℤ)) (cumL ml Γ) := by
    rw [f6 121 (by omega)]; show sT.core.ptrs 121 = _; rw [r6, x3_121, bAddr_cum n k BG BG' ml _ hmlp Γ]
  have hfl : ∀ j < Kc k n, sT.intMem (recA k (s.core.ptrs 12) (Kc k n) + j) =
      (if idxR k s.intMem (s.core.ptrs 12) j then 1 else 0) ∧
      ROr (v0.core.ptrs 72) LLb n cap (recA k (s.core.ptrs 12) (Kc k n) + j) := by
    intro j hj
    have hj' : (j : ℤ) < Kc k n := by exact_mod_cast hj
    refine ⟨?_, Or.inl (by rw [v72, v52]; omega)⟩
    rw [sTi _ (by omega)]; exact L.flag j hj
  have hP : ∀ j < Kc k n, 0 < (if idxR k s.intMem (s.core.ptrs 12) j then (1 : ℤ) else 0) →
      (pairOf n k (Dseq k n j)).1 ≠ 0 ∧ (pairSupport (pairOf n k (Dseq k n j))).card ≤ k ∧
      RecSites k sT.intMem (s.core.ptrs 12 + 1 + j * (3 * k + 3)) (pairOf n k (Dseq k n j)) (siteOf hn (Dseq k n j)) := by
    intro j hj hpos
    have hidx : idxR k s.intMem (s.core.ptrs 12) j := by by_contra hc; rw [if_neg hc] at hpos; omega
    obtain ⟨hv, hp1⟩ := (idxR_iff hn s.intMem _ hR j hj).1 hidx
    refine ⟨hp1, ?_, recSites_of hn sT.intMem _ hRM j hj hv⟩
    rw [card_pairOf (Dseq_inRange k n hn j) hv]; exact s_le (Dseq_inRange k n hn j)
  have hrecRO : ∀ j < Kc k n, ∀ i : ℕ, i ≤ 3 * k + 2 →
      ROr (v0.core.ptrs 72) LLb n cap (s.core.ptrs 12 + 1 + j * (3 * k + 3) + i) := by
    intro j hj i hi
    have := hrecb j hj i hi; unfold recA at this
    exact Or.inl (by omega)
  have hblkAt : ∀ l < Γ, ∀ i < ml (l + 1), BlockAt sT.intMem sT.core.mem z.intMem n k BG BG' (l + 1)
      (flev P.t P.m (l + 1)) (blkBase n k BG BG' ml (BB + (Gbits n k P h v0 : ℤ)) l + i * bsz n k BG BG' (l + 1))
      (bitBase n k BG BG' ml BB l + i * bbits n k BG BG' (l + 1)) := by
    intro l hl i hi
    have := r8 l hl i hi
    rw [x3_121, x3_132, x3i] at this
    exact this
  have hST : ∀ s' < Γ, sT.intMem (F + Γ + 1 + 2 * s') = bsv k s' ∧ ROr (v0.core.ptrs 72) LLb n cap (F + Γ + 1 + 2 * s') := by
    intro s' hs'
    have hs'' : (s' : ℤ) < Γ := by exact_mod_cast hs'
    refine ⟨?_, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    rw [sTi _ (by omega)]; exact (L.st s' hs').1
  have hblk := blkOK_of n k BG BG' Γ ml hmlp (flev P.t P.m) (BB + (Gbits n k P h v0 : ℤ)) BB (F + Γ + 1) sT.intMem
    z.intMem sT.core.mem cap (v0.core.ptrs 72) LLb hblkAt
    (fun w h1 h2 => zbits w h1 (by rw [bitBase_G] at h2; exact h2)) hST
    (fun w hw => Or.inr (Or.inr (by omega))) (by rw [hcap]; linarith)
  have havoid := havoid_post hn hk d0 L sT.intMem BB (by omega) sTi
    (addr := bAddr n k BG BG' ml (BB + (Gbits n k P h v0 : ℤ))) (T := cumL ml Γ) (fun g hg => by
    have := blkBase_ge n k BG BG' ml (BB + (Gbits n k P h v0 : ℤ)) (lv ml g)
    have : (0 : ℤ) ≤ ix ml g * bsz n k BG BG' (lv ml g + 1) := by positivity
    unfold bAddr; omega)

  have hrun := RE_run (machTab hn d0 v0 s.intMem (s.core.ptrs 12) (Kc k n)) x sT.intMem cap
    (v0.core.ptrs 52) (v0.core.ptrs 53) (v0.core.ptrs 70) (v0.core.ptrs 71) (v0.core.ptrs 72) LLb BG BG' y4
    (F + Γ + 1) z.intMem (cumL ml Γ) (bAddr n k BG BG' ml (BB + (Gbits n k P h v0 : ℤ)))
    (fun g => lv ml g + 1) (fun g => flev P.t P.m (lv ml g + 1)) (fun g => rhoOf n z.intMem (bBit n k BG BG' ml BB g))
    (fun g => bBit n k BG BG' ml BB g + 2 * n) (Kc k n) (fun j => pairOf n k (Dseq k n j))
    (fun j => siteOf hn (Dseq k n j)) (recA k (s.core.ptrs 12) (Kc k n)) (s.core.ptrs 12)
    (fun j => if idxR k s.intMem (s.core.ptrs 12) j then 1 else 0)
    hSC (fun w _ => by rw [y4i]) (by rw [y4m]; exact hTA) hclean h12 h50 h14 y4_0 h156 h159 h121
    hfl hP hrecRO (fun g hg => by rw [y4m]; exact hblk g hg)
    (fun g hg => bAddr_succ n k BG BG' ml _ hmlp g)
    (machTab_ok hn d0 v0 s.intMem (s.core.ptrs 12) hR (fun j => L.nl j j.isLt)) rfl rfl (fun _ => rfl) hA72
    (by omega) havoid
  refine hrun.mono (fun t ht => ?_) le_rfl
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := ht
  refine ⟨by rw [t1, y4m]; rfl, by rw [t4, f4]; rfl, by rw [t5, f5]; rfl, fun q h1 h2 => by rw [t6 q h1, f6 q h2]; rfl,
    fun q hq => by rw [t7 q hq, f3]; rfl, fun w hw => by rw [t2 w hw]⟩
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
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
open Classical in
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (d0 : Idx n k) (x : Idx n k → ℂ) {P : RParams} {h : 0 < P.teta}
    (hm : 0 < P.m) {s y v0 : MState} (L : Lay n k (Kc k n) P h s y v0)
    (hR : RecMem n k s.intMem (s.core.ptrs 12)) (hTab : Tab s.intMem) (hp36 : 36 ≤ s.core.ptrs 12)
    (hX : ∀ jr < Kc k n, validD k (Dseq k n jr) → (pairOf n k (Dseq k n jr)).1 ≠ 0 →
      (s.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 1) : ℂ) +
        s.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 2) * Complex.I = x (recIdx hn d0 jr))
    (b : Fin (Gbits n k P h v0) → Fin 2) (sT : MState)
    (hsT : rd3Inv n k (maxbp v0 n + 3) (maxbp v0 n) (mlev P.m) (flev P.t P.m)
      (rd3Start (afterCoins y (Gbits n k P h v0) b)) (P.Gam h) sT),
    Runs RE (fix133.fin (tick sT)) (fun t => t.core.mem = memUpd sT.core.mem
        (fun j => if idxR k s.intMem (s.core.ptrs 12) j then 1 else 0)
        (fun j => s.core.ptrs 12 + 1 + j * (3 * k + 3))
        (roundV hn d0 x P h s v0 (afterCoins y (Gbits n k P h v0) b).intMem) (Kc k n) ∧
      t.output = sT.output ∧ t.durations = sT.durations ∧
      (∀ p, p < 160 → p ≠ 133 → t.core.ptrs p = sT.core.ptrs p) ∧
      (∀ q, q < 30 ∨ (36 < q ∧ q < 80) ∨ 99 < q → t.core.regs q = sT.core.regs q) ∧
      (∀ z, ROr (v0.core.ptrs 72) (celj v0 n + 3 * (P.Gam h) + 2) n (k * ((P.Gam h) + 1) + 1) z →
        t.intMem z = sT.intMem z))
      (RECost k (cumL (mlev P.m) (P.Gam h)) (Kc k n) (fun g => lv (mlev P.m) g + 1)) :=
  @LindbladStructLearn.Mach.B.RE_after
end LindbladStructLearn.Mach.B
