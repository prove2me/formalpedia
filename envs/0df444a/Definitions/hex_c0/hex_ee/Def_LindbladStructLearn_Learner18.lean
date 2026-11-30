-- Prove2me | Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
-- name    : LindbladStructLearn_Learner18
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:01.872823+00:00
-- url     : https://prove2.me/theorems/c0ee7742-8d08-5cc7-b2c8-7bbbf71e16bd
-- title:
--   Learner program of Theorem 5.18 (Gibbs-state structure learning) and its verification vocabulary
-- statement:
--   This file defines the learner program of Supplement Theorem 5.18 (structure learning of a $k$-local Hamiltonian from copies of its high-temperature Gibbs state $\rho_\beta = e^{-\beta H}/\mathrm{tr}\,e^{-\beta H}$) and the vocabulary used to verify it.
--
--   **The program.** `prog18 k` is one admissible program of the learner's machine, fixed once $k$ is fixed. It reuses Phase I of the session learner `prog55 k` of Theorem 5.5 (`LindbladStructLearn_Learner55`) and the round machinery of `prog13 k` (`LindbladStructLearn_Learner13`).
--
--   1. *Start* (`PRE18a`, `PRE18b`): read $n,d$ and $\beta,\varepsilon,\delta$. If $\varepsilon\ge 1$ the program halts at once (output $0$). Otherwise it sets the Phase-I accuracy $\eta=\varepsilon/(5\cdot 4^k)$.
--   2. *Phase I* (classical shadows): with the replacement channel $\rho\mapsto\mathrm{tr}(\rho)\,\rho_\beta$, the estimates of Theorem 5.5 give $\hat E_P\approx \mathrm{tr}(\sigma_P\rho_\beta)/4^{|P|}$ for every $k$-local Pauli $P$.
--   3. *Setup* (`INIT18 = INIT13; ZINV; PARAM18`): zero the records of size $>k$, compute the number of rounds $T=\lceil\log_2(1/\varepsilon)\rceil$, the truncation order $m$ of the cluster expansion, and the memory layout.
--   4. *Rounds* (`ROUND18; UPD13`, $T$ times): one step $x\leftarrow \mathrm{Round}_{2^{-j}/4}\big(x-\hat F(x)\big)$ of Algorithm 5, where
--   $$\hat F_P(x)=\frac{T_m(x)_P-4^{|P|}\hat E_P}{-i\beta},$$
--   and $T_m(x)_P$ is the order-$m$ truncated cluster expansion of $\mathrm{tr}(\sigma_P e^{\beta\sum_Q x_Q\sigma_Q})/\mathrm{tr}(e^{\beta\sum_Q x_Q\sigma_Q})$, computed exactly by a depth-first enumeration of connected clusters containing $P$ (`DFS`, `NEWL`, `INCEXC`) and, for each cluster, a Möbius sum over its subsets of truncated moment quotients (`LEAF2`, `MOB`, `TM`). A degree check (`IDX`) sets $\hat F=0$ if some qubit lies in more than $d$ active terms.
--
--   **Vocabulary.** The file also defines the polymer weights `Wt`, multiplicativity `Mult`, separated/connected sets, the truncated quotient coefficients `qcoef`, the truncated expansion `Tm`, the record layout and pure tables used by the machine routines, the step budgets (`ROUNDcost`, `DFScost`, `LEAFcost`, `PARAMcost`, `Ntot18`), and the invariants (`RLay`, `DInv18`) used in the verification.
--
--   **Formalization Note** The definitions are self-contained Lean code importing `Definitions.Def_LindbladStructLearn_Learner13`; a few elementary lemmas needed inside definitions (e.g. trace linearity for a linear functional, existence of record indices) are included.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, STOC 2027 submission #322, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/322.pdf, Supplement Theorem 5.18 (p.52–53), Algorithm 5 (Theorem 5.11), Lemma 5.19 ([HKT24] Lemma 4.3)

import Mathlib
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.AAux
end LindbladStructLearn.AAux
namespace LindbladStructLearn.FourierAux
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.Gibbs
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.A1
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.B
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.S13
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Rec
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Supplement
end LindbladStructLearn.Supplement
namespace LindbladStructLearn.Supplement.H511
end LindbladStructLearn.Supplement.H511
namespace LindbladStructLearn.Supplement.H513
end LindbladStructLearn.Supplement.H513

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
lemma mem_pairSupport {P : Pauli n × Pauli n} (i : Fin n) :
    i ∈ pairSupport P ↔ P.1 i ≠ 0 ∨ P.2 i ≠ 0 := by
  simp [pairSupport, support]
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
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ntr_add (A B : Op (Qubits n)) : ntr (A + B) = ntr A + ntr B := by
  simp [ntr, Matrix.trace_add, add_div]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ntr_smul (c : ℂ) (A : Op (Qubits n)) : ntr (c • A) = c * ntr A := by
  simp [ntr, Matrix.trace_smul, mul_div_assoc]
end LindbladStructLearn.AAux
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma PreOut.tick {k n M T : ℕ} {t : ℝ} {x u : MState} (h : PreOut k n M T t x u) : PreOut k n M T t x (tick u) :=
  { out := h.out, dur := h.dur, mem := h.mem, p0 := h.p0, p1 := h.p1, p2 := h.p2, p3 := h.p3, p4 := h.p4,
    p10 := h.p10, p11 := h.p11, p18 := h.p18, p43 := h.p43, p45 := h.p45, p46 := h.p46, p47 := h.p47,
    p250 := h.p250, r0 := h.r0, r4 := h.r4, r5 := h.r5, r6 := h.r6, int := h.int }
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

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def clrA18 : Stmt2 := sq [rst 521 520, pin 521, rst 521 520, pin 521, pin 520]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TMinit : Stmt2 := sq [ps 520 0, pcp 521 503, rcn 520 0, rcn 521 1, .loop 501 520 clrA18, rst 503 521]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def momBody : Stmt2 := sq [rld 526 523, pin 523, rld 527 523, pin 523,
  rld 528 524, pin 524, rld 529 524, pin 524, rld 530 524, pin 524, rld 531 524, pin 524,
  rmu 532 526 528, rmu 533 527 529, rsu 532 532 533, rad 552 552 532,
  rmu 532 526 529, rmu 533 527 528, rad 532 532 533, rad 553 553 532,
  rmu 532 526 530, rmu 533 527 531, rsu 532 532 533, rad 550 550 532,
  rmu 532 526 531, rmu 533 527 530, rad 532 532 533, rad 551 551 532,
  pin 525]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def momLoop : Stmt2 := sq [rcn 550 0, rcn 551 0, rcn 552 0, rcn 553 0, pcp 523 503, pcp 524 505, ps 525 0,
  .loop 501 525 momBody]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def storeMom : Stmt2 := sq [rmu 532 550 540, rst 526 532, pin 526, rmu 532 551 540, rst 526 532, pin 526,
  rmu 532 552 540, rst 527 532, pin 527, rmu 532 553 540, rst 527 532, pin 527]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def updI : Stmt2 := sq [ild 536 531, pad 536 536 503, rld 536 532, rld 537 534, pin 534, rld 538 534, pin 534,
  rmu 537 537 536, rmu 538 538 536, rld 539 536, pin 536, rld 543 536,
  rmu 560 537 539, rmu 561 538 543, rsu 560 560 561, rad 545 545 560,
  rmu 560 537 543, rmu 561 538 539, rad 560 560 561, rad 546 546 560,
  pin 531, pin 532, pin 535]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def updV : Stmt2 := sq [rcn 545 0, rcn 546 0, pcp 534 508, ps 535 0, .loop 500 535 updI,
  rst 530 545, pin 530, rst 530 546, pin 530, pin 533]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def updLoop : Stmt2 := sq [pcp 530 504, pcp 531 506, pcp 532 507, ps 533 0, .loop 501 533 updV]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def swapK : Stmt2 := sq [pcp 537 503, pcp 503 504, pcp 504 537]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def fUpd : Stmt2 := sq [rad 541 541 542, rdi 540 540 541]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def jBodyT : Stmt2 := sq [momLoop, storeMom, updLoop, swapK, fUpd, pin 522]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TMmain : Stmt2 := sq [ps 522 0, pcp 526 509, pcp 527 510, rcn 540 1, rcn 541 0, rcn 542 1,
  .loop 502 522 jBodyT]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def qInner : Stmt2 := sq [rld 560 544, pin 544, rld 561 544, pin 544,
  rld 562 545, pin 545, rld 563 545, pde 545, pde 545, pde 545,
  rmu 564 560 562, rmu 565 561 563, rsu 564 564 565, rsu 547 547 564,
  rmu 564 560 563, rmu 565 561 562, rad 564 564 565, rsu 548 548 564,
  pin 546]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def qBody : Stmt2 := sq [rld 547 540, pin 540, rld 548 540, pin 540,
  pcp 544 511, pcp 545 542, ps 546 0, .loop 543 546 qInner,
  rst 541 547, pin 541, rst 541 548, pin 541, rad 545 545 547, rad 546 546 548,
  pin 542, pin 542, pin 543]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TMq : Stmt2 := sq [pcp 540 509, pcp 541 511, pcp 542 510, ps 543 0, rcn 545 0, rcn 546 0,
  .loop 502 543 qBody]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TM : Stmt2 := sq [TMinit, TMmain, TMq]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def cpx (a b : ℝ) : ℂ := ⟨a, b⟩
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def cAt (mem : ℤ → ℝ) (a : ℤ) : ℂ := cpx (mem a) (mem (a + 1))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def momN (mem : ℤ → ℝ) (KA TT : ℤ) (N : ℕ) : ℂ := ∑ v ∈ Finset.range N, cAt mem (KA + 2 * v) * cAt mem (TT + 4 * v + 2)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def momZ (mem : ℤ → ℝ) (KA TT : ℤ) (N : ℕ) : ℂ := ∑ v ∈ Finset.range N, cAt mem (KA + 2 * v) * cAt mem (TT + 4 * v)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def momTmp : Finset ℕ := {526, 527, 528, 529, 530, 531, 532, 533, 550, 551, 552, 553}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def updPtrs : Finset ℕ := {530, 531, 532, 533, 534, 535, 536}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def updRegs : Finset ℕ := {536, 537, 538, 539, 543, 545, 546, 560, 561}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
def qcoef (nc zc : ℕ → ℂ) : ℕ → ℂ
  | j => nc j - ∑ i : Fin j, have := i.2; qcoef nc zc i * zc (j - i)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def qPtrs : Finset ℕ := {540, 541, 542, 543, 544, 545, 546}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def qRegs : Finset ℕ := {545, 546, 547, 548, 560, 561, 562, 563, 564, 565}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def qTail : Stmt2 := sq [rst 541 547, pin 541, rst 541 548, pin 541, rad 545 545 547, rad 546 546 548,
  pin 542, pin 542, pin 543]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def jTail : Stmt2 := sq [swapK, fUpd, pin 522]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def kM (l : ℕ) (c : ℕ → ℂ) (sg : ℕ → ℕ → ℝ) (τ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℂ
  | 0 => fun v => if v = 0 then 1 else 0
  | j + 1 => fun w => ∑ i ∈ Finset.range l, c i * (sg w i : ℂ) * kM l c sg τ j (τ w i)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def cC (y0 : MState) (i : ℕ) : ℂ := cAt y0.core.mem (y0.core.ptrs 508 + 2 * i)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def sG (y0 : MState) (l w i : ℕ) : ℝ := y0.core.mem (y0.core.ptrs 507 + w * l + i)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def kMy (y0 : MState) (l : ℕ) (τ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℂ := kM l (cC y0) (sG y0 l) τ
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ncM (y0 : MState) (l N : ℕ) (τ : ℕ → ℕ → ℕ) (j : ℕ) : ℂ :=
  (∑ v ∈ Finset.range N, kMy y0 l τ j v * cAt y0.core.mem (y0.core.ptrs 505 + 4 * v + 2)) *
    (((j.factorial : ℝ))⁻¹ : ℝ)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def zcM (y0 : MState) (l N : ℕ) (τ : ℕ → ℕ → ℕ) (j : ℕ) : ℂ :=
  (∑ v ∈ Finset.range N, kMy y0 l τ j v * cAt y0.core.mem (y0.core.ptrs 505 + 4 * v)) *
    (((j.factorial : ℝ))⁻¹ : ℝ)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TMLay (s : MState) (l N m : ℕ) : Prop :=
  s.core.ptrs 503 + 2 * N ≤ s.core.ptrs 504 ∧ s.core.ptrs 504 + 2 * N ≤ s.core.ptrs 505 ∧
  s.core.ptrs 505 + 4 * N ≤ s.core.ptrs 507 ∧ s.core.ptrs 507 + N * l ≤ s.core.ptrs 508 ∧
  s.core.ptrs 508 + 2 * l ≤ s.core.ptrs 509 ∧ s.core.ptrs 509 + 2 * m ≤ s.core.ptrs 510 ∧
  s.core.ptrs 510 + 2 * m ≤ s.core.ptrs 511
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def mainPtrs : Finset ℕ := {503, 504, 522, 523, 524, 525, 526, 527, 530, 531, 532, 533, 534, 535, 536, 537}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def mainRegs : Finset ℕ := {526, 527, 528, 529, 530, 531, 532, 533, 550, 551, 552, 553, 536, 537, 538, 539,
  543, 545, 546, 560, 561, 540, 541, 542}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TMInv (y0 : MState) (l N m : ℕ) (τ : ℕ → ℕ → ℕ) (j : ℕ) (s : MState) : Prop :=
  s.intMem = y0.intMem ∧ s.output = y0.output ∧ s.durations = y0.durations ∧
  (∀ q, q ∉ mainPtrs → s.core.ptrs q = y0.core.ptrs q) ∧
  s.core.ptrs 503 = (if Even j then y0.core.ptrs 503 else y0.core.ptrs 504) ∧
  s.core.ptrs 504 = (if Even j then y0.core.ptrs 504 else y0.core.ptrs 503) ∧
  s.core.ptrs 522 = j ∧ s.core.ptrs 526 = y0.core.ptrs 509 + 2 * j ∧
  s.core.ptrs 527 = y0.core.ptrs 510 + 2 * j ∧
  (∀ q, q ∉ mainRegs → s.core.regs q = y0.core.regs q) ∧
  s.core.regs 540 = ((j.factorial : ℝ))⁻¹ ∧ s.core.regs 541 = j ∧ s.core.regs 542 = 1 ∧
  (∀ a, (a < y0.core.ptrs 503 ∨ y0.core.ptrs 504 + 2 * N ≤ a) →
    (a < y0.core.ptrs 509 ∨ y0.core.ptrs 510 + 2 * m ≤ a) → s.core.mem a = y0.core.mem a) ∧
  (∀ v < N, cAt s.core.mem (s.core.ptrs 503 + 2 * v) = kMy y0 l τ j v) ∧
  (∀ i < j, cAt s.core.mem (y0.core.ptrs 509 + 2 * i) = ncM y0 l N τ i ∧
    cAt s.core.mem (y0.core.ptrs 510 + 2 * i) = zcM y0 l N τ i)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TMPtrs : Finset ℕ := {520, 521} ∪ mainPtrs ∪ qPtrs
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TMRegs : Finset ℕ := {520, 521} ∪ mainRegs ∪ qRegs
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TMcost (l N m : ℕ) : ℕ := (7 * N + 6) + (6 + (m * (N * (l * 25 + 43) + 31 + 2) + 1)) + (m * (m * 21 + 19) + 7)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
def Sep (A B : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ B, ¬ adj a b
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
instance (A B : Finset V) : Decidable (Sep adj A B) := by unfold Sep; infer_instance
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
def comp (X : Finset V) (q : V) : Finset V :=
  X.filter (fun i => ∀ Y ∈ X.powerset, q ∈ Y → Sep adj Y (X \ Y) → i ∈ Y)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
def Conn (C : Finset V) (q : V) : Prop :=
  q ∈ C ∧ ∀ Y ⊆ C, q ∈ Y → Sep adj Y (C \ Y) → Y = C

noncomputable instance (C : Finset V) (q : V) : Decidable (Conn adj C q) := Classical.dec _
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
def nbhd (C T : Finset V) : Finset V := T.filter (fun j => j ∈ C ∨ ∃ i ∈ C, adj i j)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
def Wt (Z : Finset V → ℂ) (X : Finset V) : ℂ :=
  ∑ Y ∈ X.powerset, (-1 : ℂ) ^ (X \ Y).card * Z Y
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
def Mult (adj : V → V → Prop) (Z : Finset V → ℂ) : Prop :=
  ∀ A B : Finset V, Disjoint A B → Sep adj A B → Z (A ∪ B) = Z A * Z B
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
def OpOn (U : Finset (Fin n)) : Submodule ℂ (Op (Qubits n)) :=
  Submodule.span ℂ {M | ∃ R : Pauli n, support R ⊆ U ∧ M = pauliMatrix R}
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma support_zero' : support (0 : Pauli n) = ∅ := by
  ext i; simp [support]
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
def Aop (Y : Finset ι) : Op (Qubits n) := ∑ i ∈ Y, z i • pauliMatrix (Q i)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
def qsupp (Y : Finset ι) : Finset (Fin n) := Y.biUnion fun i => support (Q i)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
def ovl (i j : ι) : Prop := ¬ Disjoint (support (Q i)) (support (Q j))
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
instance : DecidableRel (ovl Q) := fun i j => by unfold ovl; infer_instance
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
def Zf (X : Op (Qubits n)) (Y : Finset ι) : ℂ := ntr (X * NormedSpace.exp (Aop Q z Y))
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
def csign (a b : Pauli n) : ℂ := ∏ s, if a s ≠ 0 ∧ b s ≠ 0 ∧ a s ≠ b s then -1 else 1
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
variable {l : ℕ} (Qs : Fin l → Pauli n)
def fac (v : Finset (Fin l)) (j : Fin l) : Op (Qubits n) := if j ∈ v then pauliMatrix (Qs j) else 1
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
variable {l : ℕ} (Qs : Fin l → Pauli n)
def ordProd (v : Finset (Fin l)) : Op (Qubits n) := ((List.finRange l).map (fac Qs v)).prod
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
variable {l : ℕ} (Qs : Fin l → Pauli n)
def sgnv (v : Finset (Fin l)) (i : Fin l) : ℂ :=
  (((List.finRange l).filter (fun j => decide (i < j))).map
    (fun j => if j ∈ v then csign (Qs i) (Qs j) else 1)).prod
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
def kap (c : Fin l → ℂ) (Y : Finset (Fin l)) : ℕ → Finset (Fin l) → ℂ
  | 0 => fun v => if v = ∅ then 1 else 0
  | j + 1 => fun w => ∑ i ∈ Y, c i * sgnv Qs (symmDiff w {i}) i * kap c Y j (symmDiff w {i})
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
def sdEquiv (i : Fin l) : Finset (Fin l) ≃ Finset (Fin l) where
  toFun v := symmDiff v {i}
  invFun v := symmDiff v {i}
  left_inv v := symmDiff_symmDiff_cancel_right _ _
  right_inv v := symmDiff_symmDiff_cancel_right _ _
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.B
def dec (l w : ℕ) : Finset (Fin l) := Finset.univ.filter (fun i => w / 2 ^ (i : ℕ) % 2 = 1)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.B
def enc {l : ℕ} (v : Finset (Fin l)) : ℕ := ∑ i ∈ v, 2 ^ (i : ℕ)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.B
def bv {l : ℕ} (v : Finset (Fin l)) : Fin l → Fin 2 := fun i => if i ∈ v then 1 else 0
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def SRCH : Stmt2 := sq [ild 614 613, .ite 614 610 (.ite 610 614 (ps 611 1) skp) skp, pin 613, pin 612]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ASr : Stmt2 := sq [ild 610 609, ps 611 0, ps 612 0, pcp 613 603,
  .loop 605 612 SRCH, .ite 611 10 (sq [pad 615 603 605, ist 615 610, pin 605]) skp, pin 609, pin 608]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ASB : Stmt2 := sq [ild 607 606, ps 608 0, pcp 609 606, pin 609, .loop 607 608 ASr]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def UNIb : Stmt2 := sq [ild 606 621, ASB, pin 621, pin 620]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def UNI : Stmt2 := sq [ps 605 0, pcp 606 602, ASB, ps 620 0, pcp 621 600, .loop 601 620 UNIb]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def FIND : Stmt2 := sq [ild 648 647, .ite 648 643 (.ite 643 648 (sq [pad 649 647 46, ild 644 649]) skp) skp,
  pin 647, pin 646]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CELL : Stmt2 := sq [ild 643 641, ps 644 0, ild 645 606, ps 646 0, pcp 647 606, pin 647,
  .loop 645 646 FIND, ist 642 644, pin 641, pin 642, pin 640]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ROW : Stmt2 := sq [ps 640 0, pcp 641 603, pcp 642 632, .loop 605 640 CELL]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LTBb : Stmt2 := sq [ild 606 621, ROW, pad 632 632 605, pin 621, pin 620]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LTB : Stmt2 := sq [pad 631 603 605, pcp 632 631, ps 620 0, pcp 621 600, .loop 601 620 LTBb,
  pcp 606 602, ROW, pad 633 632 605]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def POWb : Stmt2 := sq [pad 650 650 650, pin 620]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def POW : Stmt2 := sq [ps 650 1, ps 620 0, .loop 601 620 POWb]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def INCc : Stmt2 := sq [ild 664 660,
  .ite 662 10 (ist 661 664) (.ite 664 10 (sq [ist 661 11, ps 662 0]) (ist 661 10)), pin 660, pin 661, pin 620]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def INCrow : Stmt2 := sq [ps 662 1, ps 620 0, .loop 601 620 INCc, pin 663]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ZROb : Stmt2 := sq [ist 660 10, pin 660, pin 620]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def BTB : Stmt2 := sq [pcp 660 633, ps 620 0, .loop 601 620 ZROb,
  pcp 660 633, pad 661 633 601, ps 663 1, .loop 650 663 INCrow]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def MULb (d a : ℕ) : Stmt2 := sq [pad d d a, pin 620]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def REG : Stmt2 := sq [ps 637 0, ps 620 0, .loop 601 620 (MULb 637 650),
  ps 638 0, ps 620 0, .loop 605 620 (MULb 638 650),
  ps 639 0, ps 620 0, .loop 601 620 (MULb 639 601),
  pad 634 633 637, pad 635 634 637, pad 636 635 638,
  pcp 670 603, pad 671 670 650, pad 671 671 650, pad 672 671 650, pad 672 672 650,
  pad 673 672 650, pad 673 673 650, pad 673 673 650, pad 673 673 650,
  pad 674 673 637, pad 675 674 601, pad 675 675 601, pad 676 675 502, pad 676 676 502,
  pad 677 676 502, pad 677 677 502, pad 678 677 502, pad 678 678 502, pad 679 678 639]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def NEG : Stmt2 := rsu 610 601 610
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CSu : Stmt2 := sq [ild 684 682, ild 685 683,
  .ite 684 10 skp (.ite 685 10 skp (.ite 684 685 (.ite 685 684 skp NEG) NEG)), pin 682, pin 683, pin 686]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CSj : Stmt2 := sq [rcn 610 1, pcp 682 687, pcp 683 688, ps 686 0, .loop 605 686 CSu, rst 689 610, pin 689,
  pad 688 688 605, pin 690]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CSi : Stmt2 := sq [pcp 688 631, ps 690 0, .loop 601 690 CSj, pad 687 687 605, pin 691]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CSB : Stmt2 := sq [pcp 687 631, ps 691 0, pcp 689 678, .loop 601 691 CSi]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def SGj : Stmt2 := sq [ild 666 680, .ite 666 10 skp (sq [rld 611 681, rmu 612 612 611]), pin 680, pin 681, pin 668]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TGSGi : Stmt2 := sq [ild 665 696, pcp 667 692, .ite 665 10 (pad 667 667 694) (psb 667 667 694),
  pad 667 667 667, ist 697 667,
  rcn 612 1, pcp 680 696, pin 680, pad 681 699 693, pin 681, pcp 668 693, pin 668, .loop 601 668 SGj, rst 698 612,
  pin 697, pin 698, pin 696, pad 694 694 694, pad 699 699 601, pin 693]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TGSGw : Stmt2 := sq [ps 693 0, ps 694 1, pcp 699 678, pcp 696 695, .loop 601 693 TGSGi, pad 695 695 601, pin 692]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TGSG : Stmt2 := sq [ps 692 0, pcp 695 633, pcp 697 634, pcp 698 673, .loop 650 692 TGSGw]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RU : Stmt2 := sq [ild 615 651, ild 616 653, pad 617 615 615, pad 617 617 617, pad 617 617 616,
  pad 618 617 47, ild 619 618, ist 652 619, ps 618 20, pad 618 618 617, ild 619 618, pad 664 664 619,
  .ite 47 664 (psb 664 664 47) skp, pin 651, pin 652, pin 653, pin 620]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RV : Stmt2 := sq [pcp 653 669, ild 664 654, ps 620 0, .loop 605 620 RU, ist 655 664, pin 654, pin 655, pin 666]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RT : Stmt2 := sq [pcp 651 635, pcp 654 636, ps 666 0, .loop 694 666 RV, pad 669 669 605, pad 694 694 694, pin 667]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RBL : Stmt2 := sq [pcp 652 635, ps 620 0, .loop 605 620 ZRO2, pcp 655 636, ist 655 10, pin 655,
  pcp 669 631, ps 694 1, ps 667 0, .loop 601 667 RT]
where ZRO2 : Stmt2 := sq [ist 652 10, pin 652, pin 620]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TTc : Stmt2 := sq [ild 643 651, ild 644 642, .ite 643 10 skp (ps 640 0),
  .ite 643 644 (.ite 644 643 skp (ps 641 0)) (ps 641 0), pin 651, pin 642, pin 620]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def PHS : Stmt2 := .ite 645 10 (sq [rcn 620 1, rcn 621 0])
  (.ite 645 11 (sq [rcn 620 0, rcn 621 1]) (.ite 645 45 (sq [rcn 620 (-1), rcn 621 0]) (sq [rcn 620 0, rcn 621 (-1)])))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ST2 (f : ℕ) : Stmt2 := .ite f 10 (sq [rst 646 601, pin 646, rst 646 601, pin 646])
  (sq [rst 646 620, pin 646, rst 646 621, pin 646])
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TTv : Stmt2 := sq [ps 640 1, ps 641 1, pcp 642 632, ps 620 0, .loop 605 620 TTc, ild 645 654, PHS,
  ST2 640, ST2 641, pin 654, pin 647]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TTB : Stmt2 := sq [pcp 651 635, pcp 654 636, pcp 646 672, ps 647 0, .loop 650 647 TTv]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CFa : Stmt2 := sq [ild 606 621, pad 607 606 18, pde 607, pde 607, rld 611 607, pin 607, rld 612 607,
  rmu 613 600 612, rmu 614 600 611, rsu 614 601 614, rst 648 613, pin 648, rst 648 614, pin 648, pin 621, pin 620]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CFB : Stmt2 := sq [pcp 621 600, ps 620 0, pcp 648 679, .loop 601 620 CFa]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CCa : Stmt2 := sq [ild 606 660,
  .ite 606 10 (sq [rst 661 601, pin 661, rst 661 601, pin 661, rsu 615 601 615, pin 662, pin 662])
    (sq [rld 611 662, rst 661 611, pin 662, pin 661, rld 611 662, rst 661 611, pin 662, pin 661]),
  pin 660, pin 620]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TMctx : Stmt2 := sq [pcp 500 601, pcp 501 650, pcp 503 670, pcp 504 671, pcp 505 672, pcp 506 634,
  pcp 507 673, pcp 508 674, pcp 509 675, pcp 510 676, pcp 511 677]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def MOBy : Stmt2 := sq [rcn 615 1, pcp 661 674, pcp 662 679, ps 620 0, .loop 601 620 CCa, TMctx, TM,
  rmu 616 615 545, rad 602 602 616, rmu 616 615 546, rad 603 603 616, pin 663]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def MOB : Stmt2 := sq [rcn 602 0, rcn 603 0, pcp 660 633, ps 663 0, .loop 650 663 MOBy]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LEAF : Stmt2 := sq [rcn 601 0, UNI, LTB, POW, BTB, REG, CSB, TGSG, RBL, TTB, CFB, MOB]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def sitesL (im : ℤ → ℤ) (q : ℤ) : List ℤ := (List.range (im q).toNat).map (fun r => im (q + 1 + r))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def insIf (L : List ℤ) (x : ℤ) : List ℤ := if x ∈ L then L else L ++ [x]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def qsL (im : ℤ → ℤ) (LC : ℤ) (l : ℕ) : List ℤ := (List.range l).map (fun a => im (LC + a))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def uniL (im : ℤ → ℤ) (rA LC : ℤ) (l : ℕ) : List ℤ :=
  (rA :: qsL im LC l).foldl (fun L q => (sitesL im q).foldl insIf L) []
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def letAt (im : ℤ → ℤ) (k : ℕ) (q s : ℤ) : ℤ :=
  (List.range (im q).toNat).foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RecBelow (im : ℤ → ℤ) (k : ℕ) (q W : ℤ) : Prop := 0 ≤ im q ∧ im q ≤ k ∧ 0 ≤ q ∧ q + 1 + 2 * k < W
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def UNIp : Finset ℕ := {605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 620, 621}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LTBp : Finset ℕ := {606, 620, 621, 631, 632, 633, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def BTp : Finset ℕ := {620, 650, 660, 661, 662, 663, 664}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def POWBTB : Stmt2 := sq [POW, BTB]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def REGp : Finset ℕ := {620, 634, 635, 636, 637, 638, 639, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def csR (a b : ℕ → ℤ) (nU : ℕ) : ℝ :=
  (List.range nU).foldl (fun r u => if 0 < a u ∧ 0 < b u ∧ a u ≠ b u then -r else r) 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def sgR (bit : ℕ → ℤ) (cs : ℕ → ℝ) (i l : ℕ) : ℝ :=
  ((List.range l).filter (fun j => i < j)).foldl (fun r j => if 0 < bit j then r * cs j else r) 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def Rv (lm : ℤ → ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (v : ℕ) (u : ℕ) : ℤ :=
  if h : v = 0 then 0 else lm (Rv lm lt (v - 2 ^ Nat.log 2 v) u) (lt (Nat.log 2 v) u)
termination_by v
decreasing_by
  have : 0 < 2 ^ Nat.log 2 v := by positivity
  omega
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def Ev (lm ph : ℤ → ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (nU : ℕ) (v : ℕ) : ℤ :=
  if h : v = 0 then 0 else
    (Ev lm ph lt nU (v - 2 ^ Nat.log 2 v) +
      ∑ u ∈ Finset.range nU, ph (Rv lm lt (v - 2 ^ Nat.log 2 v) u) (lt (Nat.log 2 v) u)) % 4
termination_by v
decreasing_by
  have : 0 < 2 ^ Nat.log 2 v := by positivity
  omega
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def phC (e : ℤ) : ℂ := if e ≤ 0 then 1 else if e ≤ 1 then Complex.I else if e ≤ 2 then -1 else -Complex.I
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ncG (l N : ℕ) (c : ℕ → ℂ) (sg : ℕ → ℕ → ℝ) (τ : ℕ → ℕ → ℕ) (T : ℕ → ℂ) (j : ℕ) : ℂ :=
  (∑ v ∈ Finset.range N, kM l c sg τ j v * T v) * (((j.factorial : ℝ))⁻¹ : ℝ)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def sgnY (l y : ℕ) : ℝ := (-1) ^ ((Finset.range l).filter (fun a => y / 2 ^ a % 2 = 0)).card
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ASrT : Stmt2 := sq [.ite 611 10 (sq [pad 615 603 605, ist 615 610, pin 605]) skp, pin 609, pin 608]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ASrP : Finset ℕ := {605, 608, 609, 610, 611, 612, 613, 614, 615}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ASBp : Finset ℕ := {605, 607, 608, 609, 610, 611, 612, 613, 614, 615}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def fstep (im : ℤ → ℤ) (k : ℕ) (q s : ℤ) : ℤ → ℕ → ℤ :=
  fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CELLp : Finset ℕ := {640, 641, 642, 643, 644, 645, 646, 647, 648, 649}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LInv (s : MState) (k l nU : ℕ) (LC W : ℤ) (U : List ℤ) (a : ℕ) (t : MState) : Prop :=
  t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs ∧
    t.output = s.output ∧ t.durations = s.durations ∧ (∀ q, q ∉ LTBp → t.core.ptrs q = s.core.ptrs q) ∧
    t.core.ptrs 631 = W + nU ∧ t.core.ptrs 632 = W + nU + a * nU ∧ t.core.ptrs 620 = a ∧
    t.core.ptrs 621 = LC + a ∧
    (∀ x, (x < W + nU ∨ W + nU + a * nU ≤ x) → t.intMem x = s.intMem x) ∧
    (∀ a' < a, ∀ i < nU, t.intMem (W + nU + a' * nU + i) = letAt s.intMem k ((qsL s.intMem LC l)[a']!) (U[i]!))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CSp : Finset ℕ := {682, 683, 684, 685, 686, 687, 688, 689, 690, 691}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TGSGp : Finset ℕ := {665, 666, 667, 668, 680, 681, 692, 693, 694, 695, 696, 697, 698, 699}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def iteTG : Stmt2 := .ite 665 10 (pad 667 667 694) (psb 667 667 694)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def tgv (w i : ℕ) : ℤ := 2 * (if w / 2 ^ i % 2 = 1 then (w : ℤ) - 2 ^ i else (w : ℤ) + 2 ^ i)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TGBase (s : MState) (l : ℕ) (BT TG SG CS : ℤ) (p : ℕ) (st : MState) : Prop :=
  st.output = s.output ∧ st.durations = s.durations ∧
  (∀ q, q ∉ TGSGp → st.core.ptrs q = s.core.ptrs q) ∧
  (∀ q, q ≠ 611 → q ≠ 612 → st.core.regs q = s.core.regs q) ∧
  (∀ a, (a < TG ∨ TG + p ≤ a) → st.intMem a = s.intMem a) ∧
  (∀ w i : ℕ, i < l → w * l + i < p → st.intMem (TG + w * l + i) = tgv w i) ∧
  (∀ a, (a < SG ∨ SG + p ≤ a) → st.core.mem a = s.core.mem a) ∧
  (∀ w i : ℕ, i < l → w * l + i < p → st.core.mem (SG + w * l + i) =
      sgR (fun j => s.intMem (BT + w * l + j)) (fun j => s.core.mem (CS + i * l + j)) i l)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def InvI6 (s : MState) (l : ℕ) (BT TG SG CS : ℤ) (w i : ℕ) (y : MState) : Prop :=
  TGBase s l BT TG SG CS (w * l + i) y ∧ y.core.ptrs 692 = w ∧ y.core.ptrs 695 = BT + w * l ∧
  y.core.ptrs 693 = i ∧ y.core.ptrs 694 = 2 ^ i ∧ y.core.ptrs 699 = CS + i * l ∧
  y.core.ptrs 696 = BT + w * l + i ∧ y.core.ptrs 697 = TG + w * l + i ∧ y.core.ptrs 698 = SG + w * l + i
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def InvW (s : MState) (l : ℕ) (BT TG SG CS : ℤ) (w : ℕ) (y : MState) : Prop :=
  TGBase s l BT TG SG CS (w * l) y ∧ y.core.ptrs 692 = w ∧ y.core.ptrs 695 = BT + w * l ∧
  y.core.ptrs 697 = TG + w * l ∧ y.core.ptrs 698 = SG + w * l
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RBp : Finset ℕ := {615, 616, 617, 618, 619, 620, 651, 652, 653, 654, 655, 664, 666, 667, 669, 694}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RUp : Finset ℕ := {615, 616, 617, 618, 619, 620, 651, 652, 653, 664}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def GI (s : MState) (l nU : ℕ) (LT R E : ℤ) (V x0 : ℕ) (st : MState) : Prop :=
  st.core.mem = s.core.mem ∧ st.core.regs = s.core.regs ∧ st.output = s.output ∧ st.durations = s.durations ∧
  (∀ a, (a < R ∨ E + 2 ^ l ≤ a) → st.intMem a = s.intMem a) ∧
  (∀ v : ℕ, v < V → ∀ x : ℕ, x < nU → st.intMem (R + v * nU + x) =
    Rv (fun a b => s.intMem (4 + 4 * a + b)) (fun t x => s.intMem (LT + t * nU + x)) v x) ∧
  (∀ v : ℕ, v < V → st.intMem (E + v) = Ev (fun a b => s.intMem (4 + 4 * a + b))
    (fun a b => s.intMem (20 + 4 * a + b)) (fun t x => s.intMem (LT + t * nU + x)) nU v) ∧
  (∀ x : ℕ, x < x0 → st.intMem (R + V * nU + x) =
    Rv (fun a b => s.intMem (4 + 4 * a + b)) (fun t x => s.intMem (LT + t * nU + x)) V x)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RVp : Finset ℕ := {615, 616, 617, 618, 619, 620, 651, 652, 653, 654, 655, 664, 666}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RTp : Finset ℕ := {615, 616, 617, 618, 619, 620, 651, 652, 653, 654, 655, 664, 666, 667, 669, 694}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TTp : Finset ℕ := {620, 640, 641, 642, 643, 644, 645, 646, 647, 651, 654}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TTt : Stmt2 := sq [ild 645 654, PHS, ST2 640, ST2 641, pin 654, pin 647]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CFp : Finset ℕ := {606, 607, 620, 621, 648}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def MOBp : Finset ℕ := TMPtrs ∪ {500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 606, 620, 660, 661, 662, 663}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def MOBr : Finset ℕ := TMRegs ∪ {602, 603, 611, 615, 616}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def cyv (mem : ℤ → ℝ) (CF : ℤ) (y : ℕ) (i : ℕ) : ℂ := if y / 2 ^ i % 2 = 1 then cAt mem (CF + 2 * i) else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def mobVal (mem : ℤ → ℝ) (l m : ℕ) (W CF : ℤ) (τ : ℕ → ℕ → ℕ) (y : ℕ) : ℂ :=
  ∑ j ∈ Finset.range m, LindbladStructLearn.Gibbs.qcoef
    (ncG l (2 ^ l) (cyv mem CF y) (fun w i => mem (W + 8 * 2 ^ l + w * l + i)) τ
      (fun v => cAt mem (W + 4 * 2 ^ l + 4 * v + 2)))
    (ncG l (2 ^ l) (cyv mem CF y) (fun w i => mem (W + 8 * 2 ^ l + w * l + i)) τ
      (fun v => cAt mem (W + 4 * 2 ^ l + 4 * v))) j
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def MOBInv (s : MState) (l m : ℕ) (BT W CF : ℤ) (τ : ℕ → ℕ → ℕ) (y : ℕ) (t : MState) : Prop :=
  t.intMem = s.intMem ∧ t.output = s.output ∧ t.durations = s.durations ∧
  (∀ q, q ∉ MOBp → t.core.ptrs q = s.core.ptrs q) ∧ t.core.ptrs 502 = m ∧
  t.core.ptrs 660 = BT + y * l ∧ t.core.ptrs 663 = y ∧
  (∀ q, q ∉ MOBr → t.core.regs q = s.core.regs q) ∧
  (∀ a, (a < W ∨ W + 4 * 2 ^ l ≤ a) → (a < W + 8 * 2 ^ l + 2 ^ l * l ∨
      W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ a) → t.core.mem a = s.core.mem a) ∧
  cpx (t.core.regs 602) (t.core.regs 603) =
    ∑ y' ∈ Finset.range y, (sgnY l y' : ℂ) * mobVal s.core.mem l m W CF τ y'
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LEAF2 : Stmt2 := sq [rcn 601 0, UNI, LTB, POWBTB, REG, CSB, TGSG, RBL, TTB, CFB, MOB]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ltF (im : ℤ → ℤ) (k : ℕ) (qs U : List ℤ) : ℕ → ℕ → ℤ := fun t x => letAt im k (qs[t]!) (U[x]!)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def rtF (im : ℤ → ℤ) (k : ℕ) (rA : ℤ) (U : List ℤ) : ℕ → ℤ := fun x => letAt im k rA (U[x]!)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def tauF (w i : ℕ) : ℕ := if w / 2 ^ i % 2 = 1 then w - 2 ^ i else w + 2 ^ i
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def sgF (lt : ℕ → ℕ → ℤ) (nU l : ℕ) : ℕ → ℕ → ℝ :=
  fun w i => sgR (fun j => ((w / 2 ^ j % 2 : ℕ) : ℤ)) (fun j => csR (lt i) (lt j) nU) i l
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def lmT (im : ℤ → ℤ) : ℤ → ℤ → ℤ := fun a b => im (4 + 4 * a + b)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def phT (im : ℤ → ℤ) : ℤ → ℤ → ℤ := fun a b => im (20 + 4 * a + b)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def T1F (im : ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (nU : ℕ) (v : ℕ) : ℂ :=
  if ∀ x < nU, Rv (lmT im) lt v x = 0 then phC (Ev (lmT im) (phT im) lt nU v) else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def TPF (im : ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (rt : ℕ → ℤ) (nU : ℕ) (v : ℕ) : ℂ :=
  if ∀ x < nU, Rv (lmT im) lt v x = rt x then phC (Ev (lmT im) (phT im) lt nU v) else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def zF (mem : ℤ → ℝ) (k : ℕ) (β : ℝ) (q : ℤ) : ℂ := cpx (β * mem (q + 3 * k + 2)) (-(β * mem (q + 3 * k + 1)))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def cY (mem : ℤ → ℝ) (k : ℕ) (β : ℝ) (qs : List ℤ) (y i : ℕ) : ℂ :=
  if y / 2 ^ i % 2 = 1 then zF mem k β (qs[i]!) else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def leafVal (im : ℤ → ℤ) (mem : ℤ → ℝ) (k l m : ℕ) (β : ℝ) (rA LC : ℤ) : ℂ :=
  let qs := qsL im LC l
  let U := uniL im rA LC l
  let lt := ltF im k qs U
  ∑ y ∈ Finset.range (2 ^ l), (sgnY l y : ℂ) * ∑ j ∈ Finset.range m,
    LindbladStructLearn.Gibbs.qcoef
      (ncG l (2 ^ l) (cY mem k β qs y) (sgF lt U.length l) tauF (TPF im lt (rtF im k rA U) U.length))
      (ncG l (2 ^ l) (cY mem k β qs y) (sgF lt U.length l) tauF (T1F im lt U.length)) j
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LEAFp : Finset ℕ := UNIp ∪ LTBp ∪ BTp ∪ REGp ∪ CSp ∪ TGSGp ∪ RBp ∪ TTp ∪ CFp ∪ MOBp
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LEAFr : Finset ℕ := MOBr ∪ {601, 610, 611, 612, 613, 614, 620, 621}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LEAFi (k l : ℕ) : ℕ := k * (l + 1) * (l + 2) + 2 ^ l * l * 2 + 2 ^ l * (k * (l + 1)) + 2 ^ l
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LEAFm (l m : ℕ) : ℕ := 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m + l * l + 2 * l
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LEAFcost (k l m : ℕ) : ℕ :=
  let K := k * (l + 1)
  let N := 2 ^ l
  1 + ((l + 1) * (k * (k * (l + 1) * 9 + 14) + 10) + 10) + ((l + 1) * (K * (k * 10 + 14) + 10) + 12) +
    (N * (l * 11 + 6) + l * 9 + 12) + (l * 8 + K * 4 + 40) + (l * (l * (K * 15 + 12) + 8) + 8) +
    (N * (l * (l * 10 + 30) + 10) + 6) + (N * (K * 22 + 12) + l * 12 + K * 5 + 20) + (N * (K * 14 + 30) + 6) +
    (l * 18 + 6) + (N * (l * 16 + 40 + TMcost l N m) + 6)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def MEMb : Stmt2 := sq [ild 733 732, .ite 733 731 (.ite 731 733 (ps 730 1) skp) skp, pin 732, pin 734]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def MEMS (a L : ℕ) : Stmt2 := sq [pcp 732 a, ps 734 0, .loop L 734 MEMb]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ENT : Stmt2 := sq [ild 731 728, ps 730 0, MEMS 740 741, MEMS 742 743, MEMS 744 745, MEMS 708 716,
  .ite 730 10 (sq [pad 735 708 716, ist 735 731, pin 716]) skp, pin 728, pin 729]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def SITE : Stmt2 := sq [ild 725 724, pad 726 701 725, ild 727 726, pad 726 702 725, ild 728 726, ps 729 0,
  .loop 727 729 ENT, pin 724, pin 723]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def NEWL : Stmt2 := sq [.ite 720 10 (.ite 10 720 (pcp 721 700) (pcp 721 720)) (pcp 721 720),
  ild 722 721, ps 716 0, ps 723 0, pcp 724 721, pin 724, .loop 722 723 SITE]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def GCPb : Stmt2 := sq [ild 739 717, ist 718 739, pin 717, pin 718, pin 719]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def GCP (count : ℕ) : Stmt2 := sq [ps 719 0, .loop count 719 GCPb]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CPYb : Stmt2 := sq [ild 715 747, ist 748 715, pin 747, pin 748, pin 749]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LEAFC : Stmt2 := sq [pcp 747 740, pin 747, pcp 748 707, ps 749 1, .loop 741 749 CPYb,
  psb 601 741 11, pcp 600 707, pcp 602 700, pcp 603 706, pcp 502 703, LEAF2, rad 700 700 602, rad 701 701 603]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def INCEXC : Stmt2 := sq [ild 720 742, NEWL,
  pad 736 710 704, pcp 737 741, pin 737, ist 736 737,
  pad 737 743 716, pde 737, pcp 738 736, pin 738, ist 738 737, pin 738, ist 738 745,
  pcp 717 740, pcp 718 736, pin 718, pin 718, pin 718, GCP 741, ist 718 720,
  pcp 717 742, pin 717, pad 718 736 712, pcp 737 743, pde 737, GCP 737,
  pcp 717 708, GCP 716,
  pcp 717 744, pad 718 736 713, GCP 745,
  pcp 717 742, pin 717, pcp 718 742, GCP 737,
  pad 718 744 745, ist 718 720,
  pcp 738 710, pin 738, ist 738 737, pin 738, pcp 737 745, pin 737, ist 738 737,
  pin 709, pin 709, pad 710 710 704, pad 710 710 704]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def STEP : Stmt2 := sq [pde 709, psb 710 710 704,
  ild 741 710, pcp 746 710, pin 746, ild 743 746, pin 746, ild 745 746,
  pcp 740 710, pin 740, pin 740, pin 740, pad 742 710 712, pad 744 710 713,
  .ite 743 10 LEAFC (.ite 703 741 LEAFC INCEXC)]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def DFS : Stmt2 := sq [rcn 700 0, rcn 701 0, pcp 710 705, ps 737 1, ist 710 737,
  pcp 738 710, pin 738, ps 737 0, ist 738 737, pin 738, ist 738 737,
  pcp 740 710, pin 740, pin 740, pin 740, ist 740 737, ps 741 1, ps 743 0, ps 745 0,
  pad 742 710 712, pad 744 710 713, ps 720 0, NEWL,
  pcp 717 708, pcp 718 742, GCP 716, pcp 738 710, pin 738, ist 738 716,
  ps 709 1, pad 710 710 704, .loop 709 10 STEP]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def IDXZ : Stmt2 := sq [pcp 874 850, ps 875 0, .loop 0 875 (sq [ist 874 10, pin 874, pin 875])]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CNTs : Stmt2 := sq [ild 879 878, pad 880 850 879, ild 881 880, pin 881, ist 880 881, pin 878, pin 877]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def FILs : Stmt2 := sq [ild 879 878, pad 880 850 879, ild 881 880, pad 882 851 879, ild 883 882,
  pad 883 883 881, ist 883 871, pin 881, ist 880 881, pin 878, pin 877]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RECb (body : Stmt2) : Stmt2 := sq [pad 873 871 18, pde 873, pde 873, rld 874 873, pin 873, rld 875 873,
  rmu 876 874 874, rmu 877 875 875, rad 876 876 877,
  .iteR 876 skp (sq [ild 876 871, ps 877 0, pcp 878 871, pin 878, .loop 876 877 body]),
  pad 871 871 18, pin 870]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RECS (body : Stmt2) : Stmt2 := sq [pcp 871 12, pin 871, ps 870 0, .loop 14 870 (RECb body)]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def DEGb : Stmt2 := sq [ild 878 874, .ite 878 853 skp (ps 830 1), ist 875 876, pad 876 876 853, pin 874,
  pin 875, pin 877]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def IDX : Stmt2 := sq [IDXZ, RECS CNTs, ps 830 0, pcp 874 850, pcp 875 851, pcp 876 852, ps 877 0,
  .loop 0 877 DEGb, .ite 830 10 (sq [IDXZ, RECS FILs]) skp]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def POW4 : Stmt2 := sq [rmu 888 888 852, pin 877]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RDFS : Stmt2 := sq [pcp 700 871, rad 600 850 899, DFS,
  rcn 888 1, ild 876 871, ps 877 0, .loop 876 877 POW4,
  pcp 873 871, pin 873, rld 889 873, pin 873, rld 890 873,
  rmu 889 889 888, rmu 890 890 888, rsu 889 700 889, rsu 890 701 890,
  rsu 886 899 890, rdi 886 886 851, rdi 887 889 851]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RB1R : Stmt2 := sq [rld 874 872, rmu 874 874 874,
  .iteR 874 (sq [rcn 886 0, rcn 887 0]) (.ite 830 10 RDFS (sq [rcn 886 0, rcn 887 0])),
  rst 884 886, pin 884, rst 884 887, pin 884,
  pad 871 871 18, pde 872, pde 872, pde 872, pin 870]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RL : Stmt2 := sq [pcp 701 850, pcp 702 851, pcp 703 854, pcp 704 859, pcp 705 858, pcp 706 857,
  pcp 707 855, pcp 708 856, pcp 712 860, pcp 713 861,
  pcp 871 12, pin 871, ps 872 (-2), pcp 884 862, ps 870 0, .loop 14 870 RB1R]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CPFb : Stmt2 := sq [pad 873 871 18, pde 873, pde 873, rld 874 884, pin 884, rst 873 874, pin 873,
  rld 874 884, pin 884, rst 873 874, pad 871 871 18, pin 870]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def CPF : Stmt2 := sq [pcp 871 12, pin 871, pcp 884 862, ps 870 0, .loop 14 870 CPFb]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LOADP : Stmt2 := sq [ps 899 (-2), ild 850 899, pde 899, ild 851 899, pde 899, ild 852 899, pde 899,
  ild 853 899, pde 899, ild 854 899, pde 899, ild 855 899, pde 899, ild 856 899, pde 899, ild 857 899, pde 899,
  ild 858 899, pde 899, ild 859 899, pde 899, ild 860 899, pde 899, ild 861 899, pde 899, ild 862 899,
  ps 899 4, rld 850 899, pin 899, rld 851 899, pin 899, rld 852 899]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ROUND18 : Stmt2 := sq [LOADP, rcn 899 0, IDX, RL, CPF]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def prl (d p : ℕ) : Stmt2 := .ins (.pointerReal d p)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def MULP (d a b c : ℕ) : Stmt2 := sq [ps d 0, ps c 0, .loop b c (sq [pad d d a, pin c])]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def PRE18a : Stmt2 := sq [ps 300 0, rld 300 300, pin 300, rld 301 300, pin 300, rld 302 300, rcn 303 1,
  rsu 304 303 301]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def PRE18b (k : ℕ) : Stmt2 := sq [rcn 305 (1 / (5 * 4 ^ k)), rmu 306 301 305, ps 307 1, rst 307 300, pin 307,
  rst 307 306, pin 307, rst 307 302]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def dbl18 : Stmt2 := sq [rsu 305 302 306, .iteR 305 (ps 311 0) (sq [rad 306 306 306, pin 310])]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def mBody : Stmt2 := sq [rsu 905 909 908, .iteR 905 (ps 910 0) (sq [rdi 909 909 907, pin 854])]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def POW2b : Stmt2 := sq [pad 922 922 922, pin 905]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def PARAM18 (k : ℕ) : Stmt2 := sq [
  ps 900 1, rld 900 900, pin 900, rld 901 900, rcn 903 (5 * 4 ^ k), rmu 902 901 903,
  ps 901 1, ild 853 901,
  rcn 301 0, rad 301 902 301, rcn 302 1, ps 310 0, ps 311 1, rcn 307 0, rad 306 301 307, .loop 311 10 dbl18,
  MULP 904 46 853 905,
  prl 904 904, rcn 905 2, rad 904 904 905, rcn 905 8, rmu 904 904 905, rcn 905 1, rdi 906 905 904,
  rad 907 900 900, rdi 907 906 907,
  rmu 908 900 902, rcn 905 (1 / 40), rmu 908 908 905,
  MULP 904 46 853 905, prl 909 904, rcn 905 1, rad 909 909 905, rcn 905 220, rmu 909 909 905,
  rmu 909 909 906, rdi 909 909 907,
  ps 854 1, ps 910 1, .loop 910 10 mBody,
  MULP 911 14 18 905, pad 911 911 12, pin 911, pad 912 911 0, pad 913 912 0,
  MULP 914 0 853 905, pad 914 914 913, pad 915 914 854, pad 916 915 904, pad 917 916 14, pad 917 917 14,
  pcp 918 854, pin 918, pcp 919 918, pin 919, MULP 920 46 918 905, MULP 921 920 919 905,
  ps 922 1, ps 905 0, .loop 854 905 POW2b,
  MULP 923 922 854 905, pad 921 921 923, pad 921 921 923, MULP 923 922 920 905, pad 921 921 923,
  pad 921 921 922, pad 924 917 921,
  pcp 925 904, pin 925, pin 925, MULP 926 854 925 905,
  ps 927 3, pad 927 927 854, pad 927 927 926, pad 927 927 926, ps 928 3, pad 928 928 854, pad 929 928 926,
  ps 930 (-2), ist 930 911, pde 930, ist 930 912, pde 930, ist 930 913, pde 930, ist 930 853, pde 930,
  ist 930 854, pde 930, ist 930 914, pde 930, ist 930 915, pde 930, ist 930 917, pde 930, ist 930 924, pde 930,
  ist 930 927, pde 930, ist 930 928, pde 930, ist 930 929, pde 930, ist 930 916,
  rcn 905 2, rdi 931 900 905, ps 930 4, rst 930 931, pin 930, rst 930 900, pin 930, rcn 905 4, rst 930 905,
  ps 930 1, ist 930 310]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def zBody : Stmt2 := sq [ild 304 300, .ite 304 46 skp (rst 301 309), pad 300 300 18, pde 301, pde 301, pde 301, pin 302]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ZINV : Stmt2 := sq [pcp 300 12, pin 300, ps 301 (-2), ps 302 0, rcn 309 0, .loop 14 302 zBody]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def INIT18 (k : ℕ) : Stmt2 := sq [INIT13, ZINV, PARAM18 k]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def aT18 (k : ℕ) : ℕ := (prog55 k).length
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def aZ18 (k : ℕ) : ℕ := aT18 k + PRE18a.len + 1 + (PRE18b k).len + 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def aI18 (k : ℕ) : ℕ := aZ18 k + 2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def aRd18 (k : ℕ) : ℕ := aI18 k + (INIT18 k).len + 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def aU18 (k : ℕ) : ℕ := aRd18 k + ROUND18.len
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def aF18 (k : ℕ) : ℕ := aU18 k + UPD13.len + 2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def tail18 (k : ℕ) : List Instr :=
  PRE18a.comp (aT18 k) ++ [.core (.jle 304 (aZ18 k))] ++
  (PRE18b k).comp (aT18 k + PRE18a.len + 1) ++ [.core (.pjle 0 0 (aPRE k))] ++
  [.core (.pset 305 2), .halt 305] ++
  (INIT18 k).comp (aI18 k) ++ [.core (.pjle 0 0 (aRd18 k))] ++
  ROUND18.comp (aRd18 k) ++
  UPD13.comp (aU18 k) ++ [.core (.pjle 310 309 (aF18 k)), .core (.pjle 0 0 (aRd18 k)), .halt 12]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def prog18 (k : ℕ) : Program :=
  (((prog55 k).set 0 (.core (.pjle 0 0 (aT18 k)))).set aH (.core (.pjle 0 0 (aI18 k)))) ++ tail18 k
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def paux18 (k : ℕ) : Program := (prog18 k).set aH (.halt 12)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def M18 (k : ℕ) : Program :=
  ((prog55 k).set 0 (.core (.pjle 0 0 (aT18 k)))).set aH (.core (.pjle 0 0 (aI18 k)))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def t1 (k : ℕ) : List Instr := PRE18a.comp (aT18 k)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def t2 (k : ℕ) : List Instr := [.core (.jle 304 (aZ18 k))]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def t3 (k : ℕ) : List Instr := (PRE18b k).comp (aT18 k + PRE18a.len + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def t4 (k : ℕ) : List Instr := [.core (.pjle 0 0 (aPRE k))]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def t5 : List Instr := [.core (.pset 305 2), .halt 305]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def t6 (k : ℕ) : List Instr := (INIT18 k).comp (aI18 k)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def t7 (k : ℕ) : List Instr := [.core (.pjle 0 0 (aRd18 k))]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def t8 (k : ℕ) : List Instr := ROUND18.comp (aRd18 k)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def t9 (k : ℕ) : List Instr := UPD13.comp (aU18 k)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def t10 (k : ℕ) : List Instr := [.core (.pjle 310 309 (aF18 k)), .core (.pjle 0 0 (aRd18 k)), .halt 12]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def Mid (t u : MState) (v f : ℤ) : Prop :=
  u.intMem = t.intMem ∧ u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ u.output = t.output ∧
  u.durations = t.durations ∧
  (∀ q, q ≠ 730 → q ≠ 731 → q ≠ 732 → q ≠ 733 → q ≠ 734 → u.core.ptrs q = t.core.ptrs q) ∧
  u.core.ptrs 731 = v ∧ u.core.ptrs 730 = f
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def nlStep (C F E : List ℤ) (acc : List ℤ) (t : ℤ) : List ℤ :=
  if t ∈ C ∨ t ∈ F ∨ t ∈ E ∨ t ∈ acc then acc else acc ++ [t]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ENTT : Stmt2 := sq [.ite 730 10 (sq [pad 735 708 716, ist 735 731, pin 716]) skp, pin 728, pin 729]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ENTp : Finset ℕ := {716, 728, 729, 730, 731, 732, 733, 734, 735}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def recOf (rA v : ℤ) : ℤ := if v = 0 then rA else v
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def siteEnt (im : ℤ → ℤ) (SC SB s : ℤ) : List ℤ :=
  (List.range (im (SC + s)).toNat).map (fun j => im (im (SB + s) + j))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def newLm (im : ℤ → ℤ) (rA SC SB : ℤ) (C F E : List ℤ) (f : ℤ) : List ℤ :=
  (sitesL im (recOf rA f)).foldl (fun acc s => (siteEnt im SC SB s).foldl
    (fun acc t => if t ∈ C ∨ t ∈ F ∨ t ∈ E ∨ t ∈ acc then acc else acc ++ [t]) acc) []
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def Out (NL : ℤ) (cap : ℕ) (a : ℤ) : Prop := a < NL ∨ NL + cap ≤ a
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def SITEp : Finset ℕ := {716, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ITEf : Stmt2 := .ite 720 10 (.ite 10 720 (pcp 721 700) (pcp 721 720)) (pcp 721 720)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def NEWLp : Finset ℕ := {716, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
def toL (z : ℤ) : Fin 4 := ⟨z.toNat % 4, Nat.mod_lt _ (by norm_num)⟩
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
def rowP (row : ℕ → ℤ) : Pauli n := fun s => if ((s : ℕ) : ℤ) ∈ U then toL (row (U.idxOf ((s : ℕ) : ℤ))) else 0
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
def UOK (n : ℕ) : Prop := U.Nodup ∧ ∀ x ∈ U, 0 ≤ x ∧ x < n
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
def LOK (a : ℕ → ℤ) (N : ℕ) : Prop := ∀ u < N, 0 ≤ a u ∧ a u ≤ 3
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n) (z : ι → ℂ)
def wc (P : Pauli n) {m : ℕ} (w : Fin m → ι) : ℂ :=
  (∏ l, z (w l)) * ntr (pauliMatrix P * (List.ofFn fun l => pauliMatrix (Q (w l))).prod)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
def Qo (P : Pauli n) (Q : ι → Pauli n) : Option ι → Pauli n := fun o => o.elim P Q
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
def zo (z : ι → ℂ) : Option ι → ℂ := fun o => o.elim 0 z
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
def ntrL (X : Op (Qubits n)) : Op (Qubits n) →ₗ[ℂ] ℂ :=
  { toFun := fun M => ntr (X * M)
    map_add' := fun a b => by rw [mul_add, ntr_add]
    map_smul' := fun c a => by rw [mul_smul_comm, ntr_smul]; rfl }
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
def Eline (P : Pauli n) (Q : ι → Pauli n) (z : ι → ℂ) (S : Finset ι) (w : ℂ) : ℂ :=
  Zf Q (fun i => w * z i) (pauliMatrix P) S / Zf Q (fun i => w * z i) 1 S
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
def acoef (P : Pauli n) (Q : ι → Pauli n) (z : ι → ℂ) (S : Finset ι) (j : ℕ) : ℂ :=
  ((j.factorial : ℂ))⁻¹ * iteratedDeriv j (Eline P Q z S) 0
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
def linP (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (S : Finset ι) : ℂ :=
  ntr (pauliMatrix P * Aop Q u S)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
def Egb (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (S : Finset ι) : ℂ :=
  Zf Q u (pauliMatrix P) S / Zf Q u 1 S
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
def WordRep (j : ℕ) (F : Finset ι → ℂ) : Prop :=
  ∃ c : (Fin j → ι) → ℂ, ∀ Y, F Y = ∑ w ∈ Fintype.piFinset (fun _ : Fin j => Y), c w
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
def Tm (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (m : ℕ) (Y : Finset ι) : ℂ :=
  ∑ j ∈ Finset.range m, acoef P Q u Y j
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
def recP (im : ℤ → ℤ) (k : ℕ) (q : ℤ) : Pauli n := fun s => toL (Mach.B.letAt im k q ((s : ℕ) : ℤ))
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
structure St (V : Type*) where
  C : List V
  F : List V
  E : List V
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
noncomputable def Ext (σ : St V) : Finset (Finset V) :=
  T.powerset.filter (fun D => Conn adj D root ∧ σ.C.toFinset ⊆ D ∧ Disjoint D σ.E.toFinset ∧ D.card ≤ b)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
structure Good (σ : St V) : Prop where
  sub : σ.C.toFinset ⊆ T
  conn : Conn adj σ.C.toFinset root
  nodupC : σ.C.Nodup
  bdry : σ.F.toFinset ∪ σ.E.toFinset = nbhd adj σ.C.toFinset T \ σ.C.toFinset
  disj : Disjoint σ.F.toFinset σ.E.toFinset
  nodupF : σ.F.Nodup
  len : σ.C.length ≤ b
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
def Adm (σ : St V) (f : V) (L : List V) : Prop :=
  L.Nodup ∧ L.toFinset = T.filter (adj f) \ (σ.C.toFinset ∪ σ.F.toFinset ∪ σ.E.toFinset)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
def incS (σ : St V) (f : V) (L : List V) : St V := ⟨σ.C ++ [f], σ.F.tail ++ L, σ.E⟩
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
def excS (σ : St V) (f : V) : St V := ⟨σ.C, σ.F.tail, σ.E ++ [f]⟩
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
def dstep (newL : St V → V → List V) (g : Finset V → ℂ) : List (St V) × ℂ → List (St V) × ℂ
  | ([], a) => ([], a)
  | (σ :: rest, a) =>
    if σ.F = [] ∨ σ.C.length = b then (rest, a + g σ.C.toFinset)
    else match σ.F with
      | [] => (rest, a)
      | f :: _ => (incS σ f (newL σ f) :: excS σ f :: rest, a)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
noncomputable def pot (stack : List (St V)) : ℕ :=
  (stack.map fun σ => 2 * (Ext adj T root b σ).card - 1).sum
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
noncomputable def sval (g : Finset V → ℂ) (stack : List (St V)) : ℂ :=
  (stack.map fun σ => ∑ D ∈ Ext adj T root b σ, g D).sum
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
def st0 (r : V) (L0 : List V) : St V := ⟨[r], L0, []⟩
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
def rootSet (X : Finset ι) : Finset (Option ι) := insert none (X.map Function.Embedding.some)
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
def adjZ (im : ℤ → ℤ) (rA : ℤ) (a b : ℤ) : Prop :=
  ∃ s, s ∈ Mach.B.sitesL im (Mach.B.recOf rA a) ∧ s ∈ Mach.B.sitesL im (Mach.B.recOf rA b)

noncomputable instance (im : ℤ → ℤ) (rA : ℤ) : DecidableRel (adjZ im rA) := fun _ _ => Classical.dec _
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable (C F E : List ℤ)
def gIns (acc : List ℤ) (t : ℤ) : List ℤ := if t ∈ C ∨ t ∈ F ∨ t ∈ E ∨ t ∈ acc then acc else acc ++ [t]
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
def eV : Option ℤ → ℤ := fun o => o.elim 0 id
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St)
structure FrameAt (im : ℤ → ℤ) (fr o1 o2 : ℤ) (σ : St ℤ) : Prop where
  lc : im fr = σ.C.length
  lf : im (fr + 1) = σ.F.length
  le : im (fr + 2) = σ.E.length
  c : ∀ i < σ.C.length, im (fr + 3 + i) = σ.C[i]!
  f : ∀ i < σ.F.length, im (fr + o1 + i) = σ.F[i]!
  e : ∀ i < σ.E.length, im (fr + o2 + i) = σ.E[i]!
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St)
def CapOK (m B : ℕ) (σ : St ℤ) : Prop := σ.C.length ≤ m ∧ σ.F.length ≤ B ∧ σ.E.length ≤ B
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St)
def StackAt (im : ℤ → ℤ) (STK : ℤ) (m B : ℕ) (stk : List (St ℤ)) : Prop :=
  ∀ i (h : i < stk.length), FrameAt im (STK + ((stk.length - 1 - i : ℕ) : ℤ) * (3 + m + 2 * B : ℕ))
    (3 + m) (3 + m + B) stk[i]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St)
def GCPp : Finset ℕ := {717, 718, 719, 739}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def IB1 : List Stmt2 := [pad 736 710 704, pcp 737 741, pin 737, ist 736 737,
  pad 737 743 716, pde 737, pcp 738 736, pin 738, ist 738 737, pin 738, ist 738 745,
  pcp 717 740, pcp 718 736, pin 718, pin 718, pin 718]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def IB2 : List Stmt2 := [ist 718 720, pcp 717 742, pin 717, pad 718 736 712, pcp 737 743, pde 737]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def IB4 : List Stmt2 := [pcp 717 744, pad 718 736 713]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def IB5 : List Stmt2 := [pcp 717 742, pin 717, pcp 718 742]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def IB6 : List Stmt2 := [pad 718 744 745, ist 718 720,
  pcp 738 710, pin 738, ist 738 737, pin 738, pcp 737 745, pin 737, ist 738 737,
  pin 709, pin 709, pad 710 710 704, pad 710 710 704]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
def INCp : Finset ℕ := NEWLp ∪ GCPp ∪ {709, 710, 720, 736, 737, 738}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
def INCcost (k d lc lf le : ℕ) : ℕ :=
  k * (d * ((lc + lf + le + k * d) * 9 + 24 + 2) + 9 + 2) + 12 + 7 * (lc + 2 * lf + k * d + le) + 60
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
def INQ0 : Finset ℕ := {704, 708, 709, 710, 712, 713, 740, 741, 742, 743, 744, 745}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LB1 : List Stmt2 := [pcp 747 740, pin 747, pcp 748 707, ps 749 1]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LB2 : List Stmt2 := [psb 601 741 11, pcp 600 707, pcp 602 700, pcp 603 706, pcp 502 703]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LB3 : List Stmt2 := [rad 700 700 602, rad 701 701 603]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LCp : Finset ℕ := LEAFp ∪ {502, 600, 601, 602, 603, 715, 747, 748, 749}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
def DFSp : Finset ℕ := LEAFp ∪ NEWLp ∪ {502, 600, 601, 602, 603, 709, 710, 715, 717, 718, 719, 720, 736, 737, 738,
  739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
def DFSr : Finset ℕ := LEAFr ∪ {700, 701}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
def capB (k d m : ℕ) : ℕ := m * (k * d + 2)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
def frameS (k d m : ℕ) : ℕ := 3 + m + 2 * capB k d m
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
def NEWLc (k d m : ℕ) : ℕ := k * (d * ((m + 2 * capB k d m + k * d) * 9 + 30) + 12) + 12
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
def STEPb (k d m : ℕ) : ℕ := LEAFcost k m m + 7 * m + NEWLc k d m + 14 * frameS k d m + 98
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
def SP : List Stmt2 := [pde 709, psb 710 710 704, ild 741 710, pcp 746 710, pin 746, ild 743 746, pin 746,
  ild 745 746, pcp 740 710, pin 740, pin 740, pin 740, pad 742 710 712, pad 744 710 713]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
structure DH (s : MState) (n k d m : ℕ) (rA SC SB LCb NLb W STK : ℤ) (β : ℝ) (S : List ℤ) : Prop where
  hm : 1 ≤ m
  h700 : s.core.ptrs 700 = rA
  h701 : s.core.ptrs 701 = SC
  h702 : s.core.ptrs 702 = SB
  h703 : s.core.ptrs 703 = m
  h704 : s.core.ptrs 704 = frameS k d m
  h705 : s.core.ptrs 705 = STK
  h706 : s.core.ptrs 706 = W
  h707 : s.core.ptrs 707 = LCb
  h708 : s.core.ptrs 708 = NLb
  h712 : s.core.ptrs 712 = 3 + m
  h713 : s.core.ptrs 713 = 3 + m + capB k d m
  h10 : s.core.ptrs 10 = 0
  h11 : s.core.ptrs 11 = 1
  h18 : s.core.ptrs 18 = 3 * k + 3
  h45 : s.core.ptrs 45 = 2
  h46 : s.core.ptrs 46 = k
  h47 : s.core.ptrs 47 = 4
  h600r : s.core.regs 600 = β
  hTab : LindbladStructLearn.Mach.A1.Tab s.intMem
  hS0 : ∀ q ∈ S, 0 < q
  hrec : ∀ q ∈ rA :: S, RecBelow s.intMem k q LCb ∧ q + 3 * k + 2 < W
  hsite : ∀ q ∈ rA :: S, ∀ x ∈ sitesL s.intMem q, 0 ≤ x ∧ x < n
  hlet : ∀ q ∈ rA :: S, ∀ r : ℤ, 0 ≤ r → r < s.intMem q →
    1 ≤ s.intMem (q + 1 + k + r) ∧ s.intMem (q + 1 + k + r) ≤ 3
  hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ siteEnt s.intMem SC SB x ↔ t ∈ S ∧ x ∈ sitesL s.intMem t
  hcnt : ∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ s.intMem (SC + x) ∧ s.intMem (SC + x) ≤ d
  hidxB : ∀ x : ℤ, 0 ≤ x → x < n → SC + x < LCb ∧ SB + x < LCb ∧ 0 ≤ s.intMem (SB + x) ∧
    ∀ j : ℤ, 0 ≤ j → j < s.intMem (SC + x) → s.intMem (SB + x) + j < LCb
  h36 : 36 ≤ LCb
  hLN : LCb + m ≤ NLb
  hNW : NLb + k * d ≤ W
  hWS : W + LEAFi k m ≤ STK
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
def nLf (im : ℤ → ℤ) (rA SC SB : ℤ) : St ℤ → ℤ → List ℤ := fun σ f => newLm im rA SC SB σ.C σ.F σ.E f
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
def gF (n : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (k : ℕ) (β : ℝ) (rA : ℤ) (m : ℕ) : Finset ℤ → ℂ :=
  fun D => Wt (Tm (recP (n := n) im k rA) (recP im k) (zF mem k β) m) (D.erase 0)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
def PrS (σ : St ℤ) : Prop := (∃ Ct, σ.C = 0 :: Ct) ∧ σ.E.Nodup
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
def MInv (s0 : MState) (k d m : ℕ) (LCb W STK : ℤ) (stk : List (St ℤ)) (a : ℂ) (u : MState) : Prop :=
  u.output = s0.output ∧ u.durations = s0.durations ∧ (∀ q, q ∉ DFSp → u.core.ptrs q = s0.core.ptrs q) ∧
  (∀ q, q ∉ DFSr → u.core.regs q = s0.core.regs q) ∧ (∀ a, a < LCb → u.intMem a = s0.intMem a) ∧
  (∀ a, a < W → u.core.mem a = s0.core.mem a) ∧ u.core.ptrs 709 = stk.length ∧
  u.core.ptrs 710 = STK + (stk.length : ℤ) * ((3 + m + 2 * capB k d m : ℕ) : ℤ) ∧
  StackAt u.intMem STK m (capB k d m) stk ∧ cpx (u.core.regs 700) (u.core.regs 701) = a
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
def PInv (s0 : MState) (k d m : ℕ) (LCb W STK : ℤ) (σ : St ℤ) (rest : List (St ℤ)) (a : ℂ) (u : MState) :
    Prop :=
  u.output = s0.output ∧ u.durations = s0.durations ∧ (∀ q, q ∉ DFSp → u.core.ptrs q = s0.core.ptrs q) ∧
  (∀ q, q ∉ DFSr → u.core.regs q = s0.core.regs q) ∧ (∀ a, a < LCb → u.intMem a = s0.intMem a) ∧
  (∀ a, a < W → u.core.mem a = s0.core.mem a) ∧ u.core.ptrs 709 = rest.length ∧
  u.core.ptrs 710 = STK + (rest.length : ℤ) * ((3 + m + 2 * capB k d m : ℕ) : ℤ) ∧
  u.core.ptrs 740 = u.core.ptrs 710 + 3 ∧ u.core.ptrs 741 = σ.C.length ∧
  u.core.ptrs 742 = u.core.ptrs 710 + (3 + m) ∧ u.core.ptrs 743 = σ.F.length ∧
  u.core.ptrs 744 = u.core.ptrs 710 + (3 + m + capB k d m) ∧ u.core.ptrs 745 = σ.E.length ∧
  FrameAt u.intMem (u.core.ptrs 710) (3 + m) (3 + m + capB k d m) σ ∧
  StackAt u.intMem STK m (capB k d m) rest ∧ cpx (u.core.regs 700) (u.core.regs 701) = a
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
def IN1 : List Stmt2 := [rcn 700 0, rcn 701 0, pcp 710 705, ps 737 1, ist 710 737,
  pcp 738 710, pin 738, ps 737 0, ist 738 737, pin 738, ist 738 737,
  pcp 740 710, pin 740, pin 740, pin 740, ist 740 737, ps 741 1, ps 743 0, ps 745 0,
  pad 742 710 712, pad 744 710 713, ps 720 0]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
def IN2 : List Stmt2 := [pcp 717 708, pcp 718 742]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
def IN3 : List Stmt2 := [pcp 738 710, pin 738, ist 738 716, ps 709 1, pad 710 710 704]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def DFScost (k d m : ℕ) : ℕ :=
  NEWLc k d m + 14 * frameS k d m + 100 +
    2 * (3 * (k * d + 2)) ^ m * (LEAFcost k m m + 7 * m + NEWLc k d m + 14 * frameS k d m + 100) + 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def actR (k : ℕ) (mem : ℤ → ℝ) (p : ℤ) (jr : ℕ) : Prop :=
  ¬ (mem (recA k p jr + 3 * k + 1) * mem (recA k p jr + 3 * k + 1) +
      mem (recA k p jr + 3 * k + 2) * mem (recA k p jr + 3 * k + 2) ≤ 0)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def actL (k K : ℕ) (mem : ℤ → ℝ) (p : ℤ) : List ℤ :=
  ((List.range K).filter (fun jr => actR k mem p jr)).map (recA k p)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def cntA (k K : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p : ℤ) (x : ℤ) : ℕ :=
  ((List.range K).filter (fun jr => actR k mem p jr ∧ x ∈ sitesL im (recA k p jr))).length
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def degOK (n k K d : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p : ℤ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x < n → cntA k K im mem p x ≤ d
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def facR (mem : ℤ → ℝ) (jr : ℕ) : ℝ := mem (-2 - 3 * (jr : ℤ))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def FhR (n k K m : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p : ℤ) (β : ℝ) (jr : ℕ) : ℂ :=
  (LindbladStructLearn.Gibbs.Tm (LindbladStructLearn.Gibbs.recP (n := n) im k (recA k p jr))
      (LindbladStructLearn.Gibbs.recP im k) (zF mem k (β / 2)) m (actL k K mem p).toFinset -
    (4 : ℂ) ^ (im (recA k p jr)).toNat * cAt mem (recA k p jr + 1)) / (-(Complex.I * β))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RecWF18 (n k : ℕ) (im : ℤ → ℤ) (q : ℤ) : Prop :=
  0 ≤ im q ∧ im q ≤ k ∧
  (∀ r : ℤ, 0 ≤ r → r < im q → 0 ≤ im (q + 1 + r) ∧ im (q + 1 + r) < n ∧
    1 ≤ im (q + 1 + k + r) ∧ im (q + 1 + k + r) ≤ 3) ∧
  (∀ r : ℤ, 0 ≤ r → r + 1 < im q → im (q + 1 + r) < im (q + 1 + (r + 1)))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
structure RLay (n k K d m : ℕ) (β : ℝ) (s : MState) : Prop where
  p0 : s.core.ptrs 0 = n
  p10 : s.core.ptrs 10 = 0
  p11 : s.core.ptrs 11 = 1
  p14 : s.core.ptrs 14 = K
  p18 : s.core.ptrs 18 = 3 * k + 3
  p45 : s.core.ptrs 45 = 2
  p46 : s.core.ptrs 46 = k
  p47 : s.core.ptrs 47 = 4
  p12 : 36 ≤ s.core.ptrs 12
  tab : LindbladStructLearn.Mach.A1.Tab s.intMem
  hm : 1 ≤ m
  c2 : s.intMem (-2) = recA k (s.core.ptrs 12) K
  c3 : s.intMem (-3) = s.intMem (-2) + n
  c4 : s.intMem (-4) = s.intMem (-3) + n
  c5 : s.intMem (-5) = d
  c6 : s.intMem (-6) = m
  c7 : s.intMem (-7) = s.intMem (-4) + n * d
  c8 : s.intMem (-8) = s.intMem (-7) + m
  c9 : s.intMem (-9) = s.intMem (-8) + k * d + 2 * K
  c10 : s.intMem (-10) = s.intMem (-9) + LEAFi k m
  c11 : s.intMem (-11) = frameS k d m
  c12 : s.intMem (-12) = 3 + m
  c13 : s.intMem (-13) = 3 + m + capB k d m
  c14 : s.intMem (-14) = s.intMem (-8) + k * d
  m4 : s.core.mem 4 = β / 2
  m5 : s.core.mem 5 = β
  m6 : s.core.mem 6 = 4
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ROUNDp : Finset ℕ := DFSp ∪ (Finset.range 13).image (· + 850) ∪ {899, 700, 701, 702, 703, 704, 705, 706, 707, 708, 712, 713, 830} ∪
  (Finset.range 30).image (· + 870)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ROUNDr : Finset ℕ := DFSr ∪ {600, 850, 851, 852, 874, 875, 876, 877, 886, 887, 888, 889, 890, 899}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ROUNDcost (n k K d m : ℕ) : ℕ := 60 + 4 * (n * 8 + 10) + 2 * K * (k * 12 + 30) + K * (DFScost k d m + k * 6 + 60)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def rho18 (k d : ℕ) : ℝ := 1 / (8 * ((k * d : ℕ) + 2))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def Rt18 (k d : ℕ) (β : ℝ) : ℝ := rho18 k d / (2 * β)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def vT18 (k d : ℕ) (β : ℝ) (m : ℕ) : ℝ := 220 * ((k * d : ℕ) + 1) * rho18 k d / Rt18 k d β ^ m
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def mOf (k d : ℕ) (β ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ m, 1 ≤ m ∧ vT18 k d β m ≤ β * ε / 40 then Nat.find h else 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def PARAMp : Finset ℕ := {305, 307, 310, 311, 853, 854} ∪ (Finset.range 32).image (· + 900)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def PARAMr : Finset ℕ := {301, 302, 305, 306, 307} ∪ (Finset.range 32).image (· + 900)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def PARAMcost (k n K d : ℕ) (β ε : ℝ) : ℕ :=
  let m := mOf k d β ε
  200 + 7 * (T13 ε + 1) + 23 * m + 12 * d + 12 * k + 4 * (k * (m + 1)) + 4 * (k * d)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def NP18 (q : ℕ) : Prop := (q < 900 ∨ 932 ≤ q) ∧ q ≠ 305 ∧ q ≠ 307 ∧ q ≠ 310 ∧ q ≠ 311 ∧ q ≠ 853 ∧ q ≠ 854
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def NR18 (q : ℕ) : Prop := (q < 900 ∨ 932 ≤ q) ∧ q ≠ 301 ∧ q ≠ 302 ∧ q ≠ 305 ∧ q ≠ 306 ∧ q ≠ 307
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
structure Fr18 (s u : MState) : Prop where
  out : u.output = s.output
  dur : u.durations = s.durations
  int : u.intMem = s.intMem
  mem : u.core.mem = s.core.mem
  ptrs : ∀ q, NP18 q → u.core.ptrs q = s.core.ptrs q
  regs : ∀ q, NR18 q → u.core.regs q = s.core.regs q
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
def zc (β : ℝ) (x : HIdx n k → ℂ) : HIdx n k → ℂ := fun Q => -(Complex.I * β) * x Q
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
def Qh : HIdx n k → Pauli n := fun Q => Q.1
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
def Ex (β : ℝ) (x : HIdx n k → ℂ) (P : HIdx n k) : ℂ := Egb P.1 Qh (zc β x) Finset.univ
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
def F18 (β : ℝ) (lam x : HIdx n k → ℂ) : HIdx n k → ℂ := fun P => (Ex β x P - Ex β lam P) / (-(Complex.I * β))
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement
variable {n k : ℕ}
def Fh18 (β : ℝ) (m : ℕ) (yhat : HIdx n k → ℂ) : ℕ → (HIdx n k → ℂ) → (HIdx n k → ℂ) :=
  fun _ x P => (Tm P.1 Qh (zc β x) m (Finset.univ.filter (fun Q => x Q ≠ 0)) - yhat P) / (-(Complex.I * β))
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
def rho18 (k d : ℕ) : ℝ := 1 / (8 * (((k * d : ℕ) : ℝ) + 2))
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
def truncOK (k d : ℕ) (β ε : ℝ) (m : ℕ) : Prop :=
  Real.exp 4 * (((k * d : ℕ) : ℝ) + 1) * (Real.exp (rho18 k d) - 1) * (1 / (rho18 k d / (2 * β))) ^ m /
    (1 - 1 / (rho18 k d / (2 * β))) ≤ β * ε / 40
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
open Classical in
def degOK18 (d : ℕ) (x : HIdx n k → ℂ) : Prop :=
  ∀ i : Fin n, ((Finset.univ.filter (fun Q : HIdx n k => x Q ≠ 0)).filter (fun Q => i ∈ support Q.1)).card ≤ d
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
open Classical in
def Fhg (d : ℕ) (β : ℝ) (m : ℕ) (yhat : HIdx n k → ℂ) : ℕ → (HIdx n k → ℂ) → (HIdx n k → ℂ) :=
  fun j x P => if degOK18 d x then Fh18 β m yhat j x P else 0
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma support_zero' : support (0 : Pauli n) = ∅ := by ext i; simp [support]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
def HtoI (Q : HIdx n k) : Idx n k :=
  ⟨(Q.1, 0), Q.2.1, by simp only [pairSupport, support_zero', Finset.union_empty]; exact Q.2.2⟩
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
def jrQ (hn : 1 ≤ n) (Q : HIdx n k) : ℕ := Classical.choose (rec_complete hn (HtoI Q))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
def vR (x : HIdx n k → ℂ) (jr : ℕ) : ℂ :=
  if validD k (Dseq k n jr) then hv2 x (pairOf n k (Dseq k n jr)) else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
def ValCells (k : ℕ) (mem : ℤ → ℝ) (p : ℤ) (K : ℕ) (x : HIdx n k → ℂ) : Prop :=
  ∀ jr < K, mem (recA k p jr + 3 * k + 1) = (vR x jr).re ∧ mem (recA k p jr + 3 * k + 2) = (vR x jr).im
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
def yR (hn : 1 ≤ n) (mem : ℤ → ℝ) (p : ℤ) (Q : HIdx n k) : ℂ :=
  (4 : ℂ) ^ (support Q.1).card * cAt mem (recA k p (jrQ hn Q) + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def PREs : Stmt2 := sq [LOADP, rcn 899 0]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def PREp : Finset ℕ := {850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 899}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def FrI (t u : MState) (X : Finset ℕ) : Prop :=
  u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ (∀ q, q ∉ X → u.core.ptrs q = t.core.ptrs q)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def entJ18 (k j : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p x : ℤ) : List ℕ :=
  (List.range j).filter (fun jr => actR k mem p jr ∧ x ∈ sitesL im (recA k p jr))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def cntJ18 (k j : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p x : ℤ) : ℕ := (entJ18 k j im mem p x).length
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def entL18 (k j : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p x : ℤ) : List ℤ := (entJ18 k j im mem p x).map (recA k p)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RECpre : Stmt2 := sq [pad 873 871 18, pde 873, pde 873, rld 874 873, pin 873, rld 875 873,
  rmu 876 874 874, rmu 877 875 875, rad 876 876 877]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RECSp : Finset ℕ := {870, 871, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def INNp : Finset ℕ := {876, 877, 878, 879, 880, 881, 882, 883}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def IMc18 (n k : ℕ) (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ) (p SC : ℤ) (j : ℕ) (im : ℤ → ℤ) : Prop :=
  (∀ x : ℤ, 0 ≤ x → x < n → im (SC + x) = cntJ18 k j im0 mem0 p x) ∧
  (∀ a, (a < SC ∨ SC + n ≤ a) → im a = im0 a)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def IMf18 (n k d : ℕ) (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ) (p SC SB LST : ℤ) (j : ℕ) (im : ℤ → ℤ) : Prop :=
  (∀ x : ℤ, 0 ≤ x → x < n → im (SC + x) = cntJ18 k j im0 mem0 p x ∧ im (SB + x) = LST + x * d ∧
    ∀ i : ℕ, i < cntJ18 k j im0 mem0 p x → im (LST + x * d + i) = (entL18 k j im0 mem0 p x)[i]!) ∧
  (∀ a, a < SC → im a = im0 a)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def IDXp : Finset ℕ := {830, 870, 871, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
structure RCtx (n k K d m : ℕ) (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ) (p SC SB LST LCb NLb FH W STK : ℤ) : Prop where
  hp : 36 ≤ p
  hSC : SC = recA k p K
  hSB : SB = SC + n
  hLST : LST = SB + n
  hLCb : LCb = LST + n * d
  hNLb : NLb = LCb + m
  hFH : FH = NLb + k * d
  hW : W = FH + 2 * K
  hSTK : STK = W + LEAFi k m
  hm : 1 ≤ m
  hwf : ∀ jr < K, facR mem0 jr ≠ 0 → RecWF18 n k im0 (recA k p jr)
  hact : ∀ jr < K, actR k mem0 p jr → facR mem0 jr ≠ 0
  hTab : LindbladStructLearn.Mach.A1.Tab im0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def IdxOK (n k K d : ℕ) (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ) (p SC SB LST : ℤ) (im : ℤ → ℤ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x < n →
    im (SC + x) = cntA k K im0 mem0 p x ∧ im (SB + x) = LST + x * d ∧
    ∀ i : ℕ, i < cntA k K im0 mem0 p x → im (LST + x * d + i) = (entL18 k K im0 mem0 p x)[i]!
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def KEEPp18 : List ℕ := [0, 10, 11, 12, 14, 18, 45, 46, 47, 701, 702, 703, 704, 705, 706, 707, 708, 712, 713,
  830, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 870, 871, 872, 884]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RDtail : Stmt2 := sq [pcp 873 871, pin 873, rld 889 873, pin 873, rld 890 873,
  rmu 889 889 888, rmu 890 890 888, rsu 889 700 889, rsu 890 701 890,
  rsu 886 899 890, rdi 886 886 851, rdi 887 889 851]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RDp18 : Finset ℕ := DFSp ∪ {700, 873, 876, 877}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RDr18 : Finset ℕ := DFSr ∪ {600, 886, 887, 888, 889, 890}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
def expR18 (n k K d m : ℕ) (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ) (p : ℤ) (β : ℝ) (jr : ℕ) : ℂ :=
  if facR mem0 jr ≠ 0 ∧ degOK n k K d im0 mem0 p then FhR n k K m im0 mem0 p β jr else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
def RBtail : Stmt2 := sq [rst 884 886, pin 884, rst 884 887, pin 884, pad 871 871 18, pde 872, pde 872, pde 872,
  pin 870]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
def RLp18 : Finset ℕ := RDp18 ∪ {870, 871, 872, 884}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
def RLr18 : Finset ℕ := RDr18 ∪ {874}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RLpreL : List Stmt2 := [pcp 701 850, pcp 702 851, pcp 703 854, pcp 704 859, pcp 705 858, pcp 706 857,
  pcp 707 855, pcp 708 856, pcp 712 860, pcp 713 861, pcp 871 12, pin 871, ps 872 (-2), pcp 884 862, ps 870 0]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def RLpreP : Finset ℕ := {701, 702, 703, 704, 705, 706, 707, 708, 712, 713, 871, 872, 884, 870}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def ZINVcost (K : ℕ) : ℕ := 10 + K * 12
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def InvZ (k : ℕ) (x : MState) (p : ℤ) (jr : ℕ) (y : MState) : Prop :=
  y.intMem = x.intMem ∧ y.output = x.output ∧ y.durations = x.durations ∧
  (∀ q, q < 300 → y.core.ptrs q = x.core.ptrs q) ∧
  y.core.ptrs 300 = recA k p jr ∧ y.core.ptrs 301 = bkA jr ∧ y.core.ptrs 302 = jr ∧ y.core.regs 309 = 0 ∧
  (∀ i < jr, y.core.mem (bkA i) = if x.intMem (recA k p i) ≤ k then x.core.mem (bkA i) else 0) ∧
  (∀ z, (∀ i < jr, z ≠ bkA i) → y.core.mem z = x.core.mem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
def Br18 (n k d m : ℕ) : ℕ := ROUNDcost n k (Kc k n) d m + updCost (Kc k n) + 2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
def Npost18 (k n d : ℕ) (β ε : ℝ) : ℕ :=
  (initCost k (Kc k n) + ZINVcost (Kc k n) + PARAMcost k n (Kc k n) d β ε + 1) +
    (T13 ε * Br18 n k d (mOf k d β ε) + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
def Ntot18 (k n d : ℕ) (β ε δ : ℝ) : ℕ :=
  20 + phase1Cost k n β (ε / (5 * 4 ^ k)) δ + Npost18 k n d β ε
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def LF (k l N m : ℕ) : ℕ :=
  1 + ((l + 1) * (k * (k * (l + 1) * 9 + 14) + 10) + 10) + ((l + 1) * (k * (l + 1) * (k * 10 + 14) + 10) + 12) +
    (N * (l * 11 + 6) + l * 9 + 12) + (l * 8 + k * (l + 1) * 4 + 40) +
    (l * (l * (k * (l + 1) * 15 + 12) + 8) + 8) +
    (N * (l * (l * 10 + 30) + 10) + 6) + (N * (k * (l + 1) * 22 + 12) + l * 12 + k * (l + 1) * 5 + 20) +
    (N * (k * (l + 1) * 14 + 30) + 6) +
    (l * 18 + 6) + (N * (l * 16 + 40 + TMcost l N m) + 6)
end LindbladStructLearn.Mach.B.C18cost

namespace LindbladStructLearn.Mach.B.C18cost
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def PQ (k d m N : ℕ) : ℕ :=
  200 + 23 * m + 12 * d + 12 * k + 4 * (k * (m + 1)) + 4 * (k * d) + 0 * N
end LindbladStructLearn.Mach.B.C18cost

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
def bR (x : HIdx n k → ℂ) (jr : ℕ) : ℂ :=
  if validD k (Dseq k n jr) then hamVec x (pairOf n k (Dseq k n jr)) else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
def fR (n k jr : ℕ) : ℝ :=
  if validD k (Dseq k n jr) ∧ (pairOf n k (Dseq k n jr)).2 = 0 ∧ (pairOf n k (Dseq k n jr)).1 ≠ 0 then 2 else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
structure DInv18 (hn : 1 ≤ n) (Prm : RParams) (d m : ℕ) (β : ℝ) (yh : HIdx n k → ℂ) (D0 : List ℝ)
    (j : ℕ) (x : HIdx n k → ℂ) (V : MState) : Prop where
  pc : V.core.pc = aRd18 k
  out : V.output = none
  C : CInv n k Prm V
  L : RLay n k (Kc k n) d m β V
  ij : V.intMem (-1) = j
  mt : V.core.mem (-1) = 1 / 4 * (1 / 2) ^ j
  fac : ∀ jr < Kc k n, V.core.mem (bkA jr) = fR n k jr
  bk : ∀ jr < Kc k n, V.core.mem (bkA jr - 1) = (bR x jr).re ∧ V.core.mem (bkA jr - 2) = (bR x jr).im
  val : ValCells k V.core.mem (V.core.ptrs 12) (Kc k n) x
  E : yR hn V.core.mem (V.core.ptrs 12) = yh
  dur : V.durations = D0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def plainB : Instr → Bool
  | .core (.const _ _) | .core (.add _ _ _) | .core (.sub _ _ _) | .core (.mul _ _ _)
  | .core (.div _ _ _) | .core (.load _ _) | .core (.store _ _) | .core (.pset _ _)
  | .core (.pcopy _ _) | .core (.pinc _) | .core (.pdec _) | .pointerAdd _ _ _ | .pointerSub _ _ _
  | .integerLoad _ _ | .integerStore _ _ | .pointerReal _ _ => true
  | _ => false
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def wfB : Stmt2 → Bool
  | .ins i => plainB i
  | .seq a b => wfB a && wfB b
  | .loop _ _ b => wfB b
  | .ite _ _ a b => wfB a && wfB b
  | .iteR _ a b => wfB a && wfB b
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
abbrev s18 (n d : ℕ) (β ε δ : ℝ) : MState := listInput [(n : ℤ), (d : ℤ)] [β, ε, δ]
end LindbladStructLearn.Mach.B


