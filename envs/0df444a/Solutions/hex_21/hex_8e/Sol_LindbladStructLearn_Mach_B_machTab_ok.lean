-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.machTab_ok
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:29:03.390225+00:00
-- url     : https://prove2.me/submissions/b0c2c15f-6a95-4af6-b6fc-b4f9beba5c09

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
lemma nbits_spec (N : ℕ) : N ≤ 2 ^ nbits N := Nat.find_spec (⟨N, Nat.lt_two_pow_self.le⟩ : ∃ b, N ≤ 2 ^ b)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
variable {n k : ℕ}
lemma recCell_D (j : ℕ) (hv : validD k (Dseq k n j)) (i : ℕ) : recCell k n j i = Dseq k n j i := by
  unfold recCell; split_ifs with h <;> simp_all
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
variable {n k : ℕ}
lemma rec_cells (im : ℤ → ℤ) (p : ℤ) (h : RecMem n k im p) (j : ℕ) (hj : j < Kc k n)
    (hv : validD k (Dseq k n j)) (i : ℕ) (hi : i ≤ 3 * k) : im (recA k p j + i) = Dseq k n j i := by
  rw [h j hj i hi, recCell_D j hv]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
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
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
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
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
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
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
variable {n k : ℕ}
lemma memR_iff (hn : 1 ≤ n) (im : ℤ → ℤ) (p : ℤ) (h : RecMem n k im p) (j : ℕ) (hj : j < Kc k n)
    (hv : validD k (Dseq k n j)) (i : Fin n) :
    memR k im p j (i : ℕ) ↔ i ∈ pairSupport (pairOf n k (Dseq k n j)) := by
  have hD := Dseq_inRange k n hn j
  have hs := s_le hD
  unfold memR
  rw [szR_eq im p h j hj, if_pos hv, supp_eq hD hv]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, he⟩
    have hr' : r < Dseq k n j 0 := by exact_mod_cast hr
    refine ⟨⟨r, hr'⟩, Fin.ext ?_⟩
    unfold siteR at he
    rw [show recA k p j + 1 + r = recA k p j + ((1 + r : ℕ) : ℤ) by push_cast; ring,
      rec_cells im p h j hj hv _ (by omega)] at he
    simp [sigE, sig]; exact_mod_cast he
  · rintro ⟨⟨r, hr⟩, he⟩
    refine ⟨r, by exact_mod_cast hr, ?_⟩
    unfold siteR
    rw [show recA k p j + 1 + r = recA k p j + ((1 + r : ℕ) : ℤ) by push_cast; ring,
      rec_cells im p h j hj hv _ (by omega), ← he]
    simp [sigE, sig]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
variable {n k : ℕ}
lemma rec_complete (hn : 1 ≤ n) (b : Idx n k) :
    ∃ j < Kc k n, validD k (Dseq k n j) ∧ pairOf n k (Dseq k n j) = b.1 := by
  obtain ⟨D, hD, hv, hP⟩ := exists_code (by omega) b.1 b.2.2
  obtain ⟨j, hj, he⟩ := Dseq_surj k n hn D hD
  refine ⟨j, hj, ?_, ?_⟩
  · exact (validD_congr k n D (Dseq k n j) hD (fun i hi => (he i hi).symm)).1 hv
  · rw [← hP]; exact (pairOf_congr k n D (Dseq k n j) hD (fun i hi => (he i hi).symm)).symm
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
variable {n k : ℕ}
lemma rec_unique (hn : 1 ≤ n) (j j' : ℕ) (hj : j < Kc k n) (hj' : j' < Kc k n) (hv : validD k (Dseq k n j))
    (hv' : validD k (Dseq k n j')) (h : pairOf n k (Dseq k n j) = pairOf n k (Dseq k n j')) : j = j' :=
  Dseq_inj k n hn j j' hj hj' (code_unique _ _ (Dseq_inRange k n hn j) hv (Dseq_inRange k n hn j') hv' h)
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
lemma lstR_nodup (im : ℤ → ℤ) (p i : ℤ) (K : ℕ) : (lstR k im p i K).Nodup := by
  classical
  unfold lstR; exact List.nodup_range.filter _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
variable {n k : ℕ}
theorem machTab_ok (hn : 1 ≤ n) (d0 : Idx n k) (v0 : MState) (im : ℤ → ℤ) (p : ℤ)
    (hR : RecMem n k im p) (hNl : ∀ j : Fin n, Nj v0 j = (lstR k im p j (Kc k n)).length) :
    U.TabOK (machTab hn d0 v0 im p (Kc k n)) := by
  -- entries of the lists are index records
  have hent : ∀ (j : Fin n) (u : ℕ) (hu : u < (lstR k im p j (Kc k n)).length),
      jrOf k im p (Kc k n) j u < Kc k n ∧ validD k (Dseq k n (jrOf k im p (Kc k n) j u)) ∧
      (pairOf n k (Dseq k n (jrOf k im p (Kc k n) j u))).1 ≠ 0 ∧
      j ∈ pairSupport (pairOf n k (Dseq k n (jrOf k im p (Kc k n) j u))) := by
    intro j u hu
    have hm : jrOf k im p (Kc k n) j u ∈ lstR k im p j (Kc k n) := by
      unfold jrOf; rw [List.getD_eq_getElem _ _ hu]; exact List.getElem_mem hu
    obtain ⟨h1, h2, h3⟩ := (lstR_mem_iff im p j _ _).1 hm
    obtain ⟨hv, hp1⟩ := (idxR_iff hn im p hR _ h1).1 h2
    exact ⟨h1, hv, hp1, (memR_iff hn im p hR _ h1 hv j).1 h3⟩
  refine ⟨fun s len hlen hle => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j c u hc => ?_,
    fun j u u' hu hu' he => ?_, fun j u hu => ?_, fun j b hb => ?_⟩
  · show 8 * len ≤ 2 ^ bsv k s
    unfold bsv
    have := nbits_spec (8 * k * (s + 1))
    nlinarith
  · exact nbits_spec _
  · show bpj v0 j + 3 ≤ maxbp v0 n + 3
    have : bpj v0 j ≤ maxbp v0 n := Finset.le_sup (f := bpj v0) (Finset.mem_range.2 j.isLt)
    omega
  · exact Finset.le_sup (f := bpj v0) (Finset.mem_range.2 j.isLt)
  · simp only [machTab] at hc
    split_ifs at hc with h
    simp at hc; rw [← hc]; exact h
  · simp only [machTab] at hu hu' he
    rw [hNl] at hu hu'
    obtain ⟨a1, a2, a3, -⟩ := hent j u hu
    obtain ⟨b1, b2, b3, -⟩ := hent j u' hu'
    have e1 := congrArg Subtype.val he
    rw [recIdx_val hn d0 _ ⟨a2, a3⟩, recIdx_val hn d0 _ ⟨b2, b3⟩] at e1
    have := rec_unique hn _ _ a1 b1 a2 b2 e1
    unfold jrOf at this
    rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hu'] at this
    exact (List.Nodup.getElem_inj_iff (lstR_nodup im p j _)).1 this
  · simp only [machTab] at hu ⊢
    rw [hNl] at hu
    obtain ⟨-, a2, a3, a4⟩ := hent j u hu
    rw [recIdx_val hn d0 _ ⟨a2, a3⟩]; exact a4
  · obtain ⟨jr, hjr, hv, hP⟩ := rec_complete hn b
    have hp1 : (pairOf n k (Dseq k n jr)).1 ≠ 0 := by rw [hP]; exact b.2.1
    have hidx : idxR k im p jr := (idxR_iff hn im p hR jr hjr).2 ⟨hv, hp1⟩
    have hmem : memR k im p jr j := (memR_iff hn im p hR jr hjr hv j).2 (by rw [hP]; exact hb)
    have hin : jr ∈ lstR k im p j (Kc k n) := (lstR_mem_iff im p j _ _).2 ⟨hjr, hidx, hmem⟩
    obtain ⟨u, hu, hue⟩ := List.getElem_of_mem hin
    refine ⟨u, by simp only [machTab]; rw [hNl]; exact hu, ?_⟩
    simp only [machTab]
    have hj : jrOf k im p (Kc k n) j u = jr := by unfold jrOf; rw [List.getD_eq_getElem _ _ hu, hue]
    apply Subtype.ext
    rw [hj, recIdx_val hn d0 _ ⟨hv, hp1⟩, hP]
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
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (d0 : Idx n k) (v0 : MState) (im : ℤ → ℤ) (p : ℤ)
    (hR : RecMem n k im p) (hNl : ∀ j : Fin n, Nj v0 j = (lstR k im p j (Kc k n)).length),
    U.TabOK (machTab hn d0 v0 im p (Kc k n)) :=
  @LindbladStructLearn.Mach.B.machTab_ok
end LindbladStructLearn.Mach.B
