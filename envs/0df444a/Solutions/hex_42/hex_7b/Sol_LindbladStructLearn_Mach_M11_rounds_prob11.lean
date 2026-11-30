-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.rounds_prob11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:43.235246+00:00
-- url     : https://prove2.me/submissions/148aca3b-d35d-48db-847c-59a8ac40500b

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
import Theorems.hex_73.hex_f5.Thm_LindbladStructLearn_Mach_M11_post_round11
import Theorems.hex_21.hex_79.Thm_LindbladStructLearn_Urs_alg4Kc
import Theorems.hex_bc.hex_de.Thm_LindbladStructLearn_Mach_M11_prog11_placed
import Theorems.hex_74.hex_4a.Thm_LindbladStructLearn_Mach_B_round_step13

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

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
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_halt {s : MState} {a : ℕ} (h : P[s.core.pc]? = some (.halt a)) (hout : s.output = none) :
    branches P n evo s = [(1, haltSt s a)] := by
  unfold branches; simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]; rw [h]
  simp only [haltSt]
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
lemma pjle_t' {s : MState} {a x y t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.pjle x y t)))
    (hc : s.core.ptrs x ≤ s.core.ptrs y) : dstep P (setpc s a) = setpc (tick s) t := by
  rw [ds_pjle_t hf hc]; rfl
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
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Kc_pos (k n : ℕ) (hn : 1 ≤ n) : 0 < Kc k n :=
  Finset.prod_pos (fun i _ => rad_pos k n hn i)
end LindbladStructLearn.Rec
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
namespace LindbladStructLearn.Dis53
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
lemma pXs_ne_zero (S : Finset (Fin n)) (hS : S.Nonempty) : pXs S ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  intro h
  have := congrFun h i
  simp [pXs, hi] at this
end LindbladStructLearn.Dis53
namespace LindbladStructLearn.Dis53
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
lemma support_pXs (S : Finset (Fin n)) : support (pXs S) = S := by
  ext i; simp [support, pXs]
end LindbladStructLearn.Dis53
namespace LindbladStructLearn.Dis53
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
lemma pairSupport_pXs (S : Finset (Fin n)) : pairSupport (pXs S, pXs S) = S := by
  simp [pairSupport, support_pXs]
end LindbladStructLearn.Dis53
namespace LindbladStructLearn.Dis53
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
lemma single_mem (k : ℕ) (hk : 1 ≤ k) (s : Fin n) :
    (pXs ({s} : Finset (Fin n)), pXs ({s} : Finset (Fin n))).1 ≠ 0 ∧
      (pairSupport (pXs ({s} : Finset (Fin n)), pXs {s})).card ≤ k := by
  refine ⟨pXs_ne_zero _ ⟨s, by simp⟩, ?_⟩
  rw [pairSupport_pXs]; simpa using hk
end LindbladStructLearn.Dis53
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_succ (N : ℕ) (s : MState) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + 1) s f = ((branches P n evo s).map fun b => b.1 * wexp P n evo N b.2 f).sum := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_det {s s' : MState} (h : branches P n evo s = [(1, s')]) (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + 1) s f = wexp P n evo N s' f := by
  rw [wexp_succ, h]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_halted {s : MState} (h : Halted s) (N : ℕ) (f : MState → ℝ≥0∞) : wexp P n evo N s f = f s := by
  induction N with
  | zero => rfl
  | succ N ih => rw [wexp_det (branches_halted h), ih]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_det_run (g : MState → MState) (m : ℕ) (s : MState)
    (h : ∀ i < m, branches P n evo (g^[i] s) = [(1, g^[i+1] s)]) (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + m) s f = wexp P n evo N (g^[m] s) f := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    rw [show N + (m + 1) = (N + 1) + m by ring, ih (fun i hi => h i (by omega)) (N + 1)]
    exact wexp_det (h m (by omega)) N f
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.wexp {m : ℕ} {s s' : MState} (h : DetRun P m s s') (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + m) s f = wexp P n evo N s' f := by
  rw [← h.2]
  apply wexp_det_run (dstep P) m s
  intro i hi
  obtain ⟨hout, ins, hpc, hdet⟩ := h.1 i hi
  rw [Function.iterate_succ_apply']
  exact branches_det P _ ins hpc hdet hout
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma w_jt {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + 1) (setpc t a) f = wexp P n evo N (setpc (tick t) tg) f := by
  have h := branches_det (n := n) (evo := evo) P (setpc t a) _ hf trivial hout
  rw [wexp_det h, pjle_t' hf hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Supplement (wexp)
variable {n k : ℕ}
lemma roundPlaced_of (P : Program) (k : ℕ) (hpl : Placed P aR (roundCode k)) (hh : P[aH]? = some (.halt 12)) :
    RoundPlaced P k := by
  unfold roundCode at hpl
  have h1 := hpl.left.left.left
  have h2 := hpl.left.left.right
  have h3 := hpl.left.right
  have h4 := hpl.right
  rw [Stmt2.comp_length] at h2
  rw [List.length_append, Stmt2.comp_length] at h3
  rw [List.length_append, List.length_append, Stmt2.comp_length, Stmt2.comp_length] at h4
  have hcl : (coinCode (aCoin k)).length = 6 := rfl
  rw [hcl] at h3 h4
  have e2 : aR + (RPre k).len = aCoin k := rfl
  have e3 : aR + ((RPre k).len + 6) = aPost k := by unfold aPost aCoin; ring
  rw [e2] at h2; rw [e3] at h3
  refine ⟨h1, h2, h3, ?_, hh⟩
  have := h4 0 Nat.zero_lt_one
  rw [add_zero] at this
  rw [show aJ k = aR + ((RPre k).len + 6 + RPostX.len) by unfold aJ aPost aCoin; ring, this]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma sum_append {M : Type*} [AddCommMonoid M] (a b : ℕ) (F : (Fin (a + b) → Fin 2) → M) :
    ∑ c : Fin (a + b) → Fin 2, F c = ∑ c1 : Fin a → Fin 2, ∑ c2 : Fin b → Fin 2, F (Fin.append c1 c2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) (fun p => F (Fin.append p.1 p.2)) F (fun p => rfl)).symm
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma sum_half (G : ℕ) : ∑ _b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma ennreal_half_pow (G : ℕ) : ((1 : ℝ≥0∞) / 2) ^ G = ENNReal.ofReal (((1 : ℝ) / 2) ^ G) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]
end LindbladStructLearn.Mach.B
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_halt (k : ℕ) : (prog55 k)[aH]? = some (.halt 12) := by
  have := placed_mid (P := prog55 k) (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297)
    [.halt 12] (roundCode k ++ (PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)]) (by simp [prog55]) aH
    (by simp only [List.length_append, len_A, Stmt2.comp_length, aH])
  have h0 := this 0 (by simp)
  simpa using h0
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_round (k : ℕ) : Placed (prog55 k) aR (roundCode k) :=
  placed_mid (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297 ++ [.halt 12])
    (roundCode k) ((PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)]) (by simp [prog55]) aR
    (by simp only [List.length_append, len_A, Stmt2.comp_length, aR, aH, List.length_singleton])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma roundPlaced55 (k : ℕ) : RoundPlaced (prog55 k) k := roundPlaced_of _ k (placed_round k) (prog55_halt k)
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

lemma idx_nonempty (k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : Nonempty (Idx n k) :=
  ⟨⟨(Dis53.pXs ({⟨0, hn⟩} : Finset (Fin n)), Dis53.pXs {⟨0, hn⟩}), Dis53.single_mem k hk ⟨0, hn⟩⟩⟩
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
lemma gam_spec (P : RParams) (h : 0 < P.teta) : 3 * (3 / 4 : ℝ) ^ (P.Gam h) ≤ P.teta / 8 :=
  Nat.find_spec (gam_exists 3 (P.teta / 8) (by positivity))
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma budget (k n T : ℕ) (t η δ : ℝ) (htη : 0 < t * η) :
    2 * (3 * (t * η) / 8) + 4 * (3 / 4 : ℝ) ^ ((prmOf k n T t η δ).Gam (by rw [prm_teta]; exact htη) + 1) +
      t * η / 8 ≤ (prmOf k n T t η δ).t * η := by
  have hg : 3 * (3 / 4 : ℝ) ^ ((prmOf k n T t η δ).Gam (by rw [prm_teta]; exact htη)) ≤ t * η / 8 :=
    gam_spec (prmOf k n T t η δ) (by rw [prm_teta]; exact htη)
  rw [pow_succ]
  show _ ≤ t * η
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma getElem?_set_ne' {α : Type} (l : List α) (z i : ℕ) (a : α) (h : i ≠ z) : (l.set z a)[i]? = l[i]? := by
  rw [List.getElem?_set]; simp [Ne.symm h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma coreProgram_set (Q : Program) (z : ℕ) (a : Instr) (i : ℕ) (h : i ≠ z) :
    (coreProgram (Q.set z a))[i]? = (coreProgram Q)[i]? := by
  unfold coreProgram
  rw [List.getElem?_map, List.getElem?_map, getElem?_set_ne' _ _ _ _ h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma ramStep_eq (R R' : RAMProgram) (c : RAMConfig) (h : R[c.pc]? = R'[c.pc]?) : RAMStep R c = RAMStep R' c := by
  unfold RAMStep; rw [h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_set_ne (Q : Program) (z : ℕ) (a : Instr) (s : MState) (h : s.core.pc ≠ z) :
    branches (Q.set z a) n evo s = branches Q n evo s := by
  have h1 := getElem?_set_ne' Q z s.core.pc a h
  have h2 := ramStep_eq (coreProgram (Q.set z a)) (coreProgram Q) s.core (coreProgram_set Q z a _ h)
  unfold branches
  simp only [h1, h2]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}

lemma branches_halted_succ (P : Program) (s : MState) (hout : s.output = none) :
    ∀ b ∈ branches P n evo s, Halted b.2 → b.2.core.pc = s.core.pc + 1 := by
  intro b hb hH
  unfold branches at hb
  simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false] at hb
  unfold Halted at hH
  revert hb
  rcases hP : P[s.core.pc]? with _ | ins
  · simp; intro hb; rw [hb] at hH; simp [hout] at hH
  · rcases ins with c | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [hP]
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rcases hb with hb | hb <;> (rw [hb] at hH; simp [hout] at hH)
    · split_ifs
      · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
      · intro hb; simp only [List.mem_map] at hb
        obtain ⟨w, _, rfl⟩ := hb
        simp [hout] at hH
    · intro hb; simp at hb; rw [hb]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}

lemma wexp_mono1 (Q : Program) (f : MState → ℝ≥0∞) (hf : ∀ s, s.output = none → f s = 0) :
    ∀ N (s : MState), wexp Q n evo N s f ≤ wexp Q n evo (N + 1) s f := by
  intro N
  induction N with
  | zero =>
    intro s
    by_cases hs : Halted s
    · rw [wexp_halted hs, wexp_halted hs]
    · have : s.output = none := by unfold Halted at hs; simpa using hs
      show f s ≤ _; rw [hf s this]; exact bot_le
  | succ N ih =>
    intro s
    rw [wexp_succ, wexp_succ]
    apply List.sum_le_sum
    intro b _
    exact mul_le_mul_right (ih b.2) _
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_mono (Q : Program) (f : MState → ℝ≥0∞) (hf : ∀ s, s.output = none → f s = 0)
    (s : MState) {N M : ℕ} (h : N ≤ M) : wexp Q n evo N s f ≤ wexp Q n evo M s f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega)).trans (wexp_mono1 Q f hf _ s)
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma setpc_self (s : MState) : setpc s s.core.pc = s := by
  cases s; rename_i c i o d w; cases c; rfl
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma resume_halt (s : MState) (a tg : ℕ) (hout : s.output = none) :
    resume tg (haltSt s a) = setpc (tick s) tg := by
  cases s; rename_i c i o d w; cases c; simp_all [resume, haltSt, setpc, tick]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
theorem sim_wexp (Q : Program) (z a tg : ℕ) (hz : Q[z]? = some (.core (.pjle 0 0 tg)))
    (f : MState → ℝ≥0∞) (hf : ∀ s, s.output = none → f s = 0) (m : ℕ) :
    ∀ W (s : MState), s.output = none →
      wexp (Q.set z (.halt a)) n evo W s (simG (n := n) (evo := evo) Q z tg m f) ≤ wexp Q n evo (W + m) s f := by
  classical
  have hzl : z < Q.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hz; cases hz
  have hPz : (Q.set z (.halt a))[z]? = some (.halt a) := by
    rw [List.getElem?_set_self hzl]
  intro W
  induction W with
  | zero =>
    intro s hs
    show simG Q z tg m f s ≤ _
    simp [simG, hs]
  | succ W ih =>
    intro s hs
    by_cases hpc : s.core.pc = z
    · have hb := branches_halt (n := n) (evo := evo) (P := Q.set z (.halt a)) (s := s) (a := a)
        (by rw [hpc]; exact hPz) hs
      rw [wexp_det hb, wexp_halted (by simp [Halted, haltSt])]
      have hG : simG (n := n) (evo := evo) Q z tg m f (haltSt s a) = wexp Q n evo m (setpc (tick s) tg) f := by
        simp only [simG, haltSt, Option.isSome_some, true_and, hpc, if_true]
        rw [← resume_halt s a tg hs]; rfl
      rw [hG, show W + 1 + m = (W + m) + 1 by ring, ← setpc_self s, hpc,
        w_jt hz le_rfl hs]
      have : tick (setpc s z) = setpc (tick s) z := rfl
      rw [show setpc (tick (setpc s z)) tg = setpc (tick s) tg by
        cases s; rename_i c i o d w; cases c; rfl]
      exact wexp_mono Q f hf _ (by omega)
    · rw [show W + 1 + m = (W + m) + 1 by ring, wexp_succ, wexp_succ, branches_set_ne Q z _ s hpc]
      apply List.sum_le_sum
      intro b hb
      apply mul_le_mul_right
      by_cases hb2 : b.2.output = none
      · exact ih b.2 hb2
      · have hH : Halted b.2 := by unfold Halted; cases h : b.2.output <;> simp_all
        have hpc2 := branches_halted_succ Q s hs b hb hH
        rw [wexp_halted hH]
        have : simG (n := n) (evo := evo) Q z tg m f b.2 = 0 := by
          simp only [simG]; rw [if_neg]; rintro ⟨-, h2⟩; omega
        rw [this]; exact bot_le
end LindbladStructLearn.Mach.S13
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
lemma placed_transfer {P P' : Program} {base : ℕ} {code : List Instr} (h : Placed P' base code)
    (he : ∀ i < code.length, P[base + i]? = P'[base + i]?) : Placed P base code := by
  intro i hi; rw [he i hi]; exact h i hi
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sum {j : ℕ} {κ : Type*} (s : Finset κ) (F : κ → Finset ι → ℂ)
    (h : ∀ a ∈ s, WordRep j (F a)) : WordRep j (fun Y => ∑ a ∈ s, F a Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WordRep.zero (ι := ι) j
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have := h1.add h2
    simpa [Finset.sum_insert ha] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma setpc_self (s : MState) (a : ℕ) (h : s.core.pc = a) : setpc s a = s := by
  obtain ⟨⟨pc, r, p, m⟩, i, o, d, w⟩ := s
  simp only at h; subst h; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma uc_ge_one : ∀ m : ℕ, 1 ≤ uc m
  | 0 => by simp [uc]
  | m + 1 => by have := uc_ge_one m; simp only [uc]; linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma uD_nonneg : ∀ m : ℕ, 0 ≤ uD m
  | 0 => by simp [uD]
  | m + 1 => by have := uD_nonneg m; simp only [uD]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
lemma uB_nonneg : ∀ m : ℕ, 0 ≤ uB m
  | 0 => le_rfl
  | m + 1 => by
    have := uB_nonneg m
    simp only [uB]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma CG_nonneg (m : ℕ) : 0 ≤ CG m := by
  have := uB_nonneg m; unfold CG; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma KK_pos (k : ℕ) : 0 < KK k := by
  have := uD_nonneg k; have := uc_ge_one k; have := CG_nonneg k
  unfold KK; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma uS_nonneg (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : 0 ≤ uS m M := by
  induction m with
  | zero => simp [uS]
  | succ m ih =>
    simp only [uS]
    exact add_nonneg hM (mul_nonneg (by positivity) (mul_nonneg ih hM))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma uL_nonneg (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : 0 ≤ uL m M := by
  induction m with
  | zero => simp [uL]
  | succ m ih =>
    simp only [uL]
    have := uS_nonneg m M hM
    exact add_nonneg zero_le_one (mul_nonneg (by positivity) (add_nonneg (mul_nonneg ih hM) this))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma CK_nonneg (k : ℕ) : 0 ≤ CK k :=
  mul_nonneg (uL_nonneg _ _ (by positivity)) (by positivity)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma KK_le_KKq (k : ℕ) : KK k ≤ KKq k := by
  have e1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have e3 : Real.exp 3 ≤ 21 := by
    have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have := Real.exp_one_lt_d9
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ ≤ 21 := by norm_num
  have hu : 0 ≤ uc k * 16 ^ k := mul_nonneg (le_trans zero_le_one (uc_ge_one k)) (by positivity)
  have hD := uD_nonneg k
  unfold KK KKq
  have a1 : 48 * Real.exp 1 * k * (uc k * 16 ^ k) ≤ 48 * 3 * k * (uc k * 16 ^ k) := by
    have : 0 ≤ (k : ℝ) * (uc k * 16 ^ k) := by positivity
    nlinarith
  have a2 : 384 * Real.exp 3 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 ≤
      384 * 21 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 := by
    have : 0 ≤ (k : ℝ) ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 := by positivity
    nlinarith
  linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma c0K_pos (k : ℕ) (hk : 1 ≤ k) : 0 < c0K k := by
  have := lt_of_lt_of_le (KK_pos k) (KK_le_KKq k)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold c0K
  exact lt_min (by positivity) (by positivity)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma c0K_le_one (k : ℕ) (hk : 1 ≤ k) : c0K k ≤ 1 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (min_le_right _ _).trans ?_
  rw [div_le_one (by positivity)]; linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma one_le_C1K (k : ℕ) (hk : 1 ≤ k) : 1 ≤ C1K k := by
  have h0 := c0K_pos k hk
  have h1 := c0K_le_one k hk
  have := CK_nonneg k
  have h256 : (1 : ℝ) ≤ 256 ^ k := one_le_pow₀ (by norm_num)
  unfold C1K
  rw [le_div_iff₀ h0]
  nlinarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.step {k n : ℕ} {p : ℤ} {s0 s s' : MState} (h : EF k n p s0 s)
    (hP : ∀ q, Kp q → s'.core.ptrs q = s.core.ptrs q) (hR : ∀ q, Kr q → s'.core.regs q = s.core.regs q)
    (hI : ∀ w, ¬ InZones k w → s'.intMem w = s.intMem w)
    (hM : ∀ w, NotMb k n p w → s'.core.mem w = s.core.mem w) : EF k n p s0 s' :=
  ⟨fun q hq => (hP q hq).trans (h.ptrs q hq), fun q hq => (hR q hq).trans (h.regs q hq),
    fun w hw => (hI w hw).trans (h.int w hw), fun w hw => (hM w hw).trans (h.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.tick {k n : ℕ} {p : ℤ} {s0 s : MState} (h : EF k n p s0 s) : EF k n p s0 (Mach.tick s) :=
  ⟨h.ptrs, h.regs, h.int, h.mem⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_nil' : sq [] = skp := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_one' (a : Stmt2) : sq [a] = a := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_cc' (a b : Stmt2) (l : List Stmt2) : sq (a :: b :: l) = .seq a (sq (b :: l)) := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.trans {p : ℤ} {s0 s1 s2 : MState} (h1 : Bs k n p s0 s1) (h2 : Bs k n p s1 s2) : Bs k n p s0 s2 :=
  ⟨fun q hq => (h2.ptrs q hq).trans (h1.ptrs q hq), fun q hq => (h2.regs q hq).trans (h1.regs q hq),
    fun w hw => (h2.int w hw).trans (h1.int w hw), fun w hw => (h2.mem w hw).trans (h1.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.tick {p : ℤ} {s0 s : MState} (h : Bs k n p s0 s) : Bs k n p s0 (Mach.tick s) :=
  ⟨fun q hq => h.ptrs q hq, fun q hq => h.regs q hq, fun w hw => h.int w hw, fun w hw => h.mem w hw⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma FrM.trans {y1 y2 y3 : MState} (h1 : FrM k y1 y2) (h2 : FrM k y2 y3) : FrM k y1 y3 :=
  ⟨fun q hq => (h2.1 q hq).trans (h1.1 q hq), fun q hq => (h2.2.1 q hq).trans (h1.2.1 q hq),
    fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.trans {p : ℤ} {Z : ℂ} {y1 y2 y3 : MState} {L1 L2 : List (ℕ × ℂ)} (h1 : WAcc k n p Z y1 y2 L1)
    (h2 : WAcc k n p Z y2 y3 L2) : WAcc k n p Z y1 y3 (L1 ++ L2) :=
  ⟨fun j hj => by rw [h2.1 j hj, h1.1 j hj, List.map_append, List.sum_append, add_assoc],
    fun a ha => (h2.2 a ha).trans (h1.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma pair_one_zero (hn : 1 ≤ n) (jr : ℕ) (hv : validD k (Dseq k n jr)) (h : ¬ isIdxD k (Dseq k n jr)) :
    (pairOf n k (Dseq k n jr)).1 = 0 := by
  have hD := Dseq_inRange k n hn jr
  have hc : ∀ r < Dseq k n jr 0, Dseq k n jr (1 + k + r) = 0 := by
    intro r hr; by_contra hne; exact h ⟨hv, s_le hD, r, hr, hne⟩
  funext i
  by_cases hi : ∃ r, r < Dseq k n jr 0 ∧ Dseq k n jr (1 + r) = (i : ℕ)
  · obtain ⟨r, hr, e⟩ := hi
    rw [(pairOf_site hD hv r hr i e.symm).1]
    apply Fin.ext
    simp only [L1, Pi.zero_apply, Fin.val_zero]
    rw [hc r hr]
  · unfold pairOf; dsimp only; rw [dif_neg hi]; rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma prog11_eq (k : ℕ) : prog11 k = M11p k ++ tail11 k := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma M11p_len (k : ℕ) : (M11p k).length = aT11 k := by simp [M11p, aT11]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma aJ_lt_aT11 (k : ℕ) : aJ k < aT11 k := aJ_lt_aT k
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma get11 (k i : ℕ) (hi : i < aT11 k) (h0 : i ≠ 0) (hH : i ≠ aH) (hJ : i ≠ aJ k) :
    (prog11 k)[i]? = (prog55 k)[i]? := by
  rw [prog11_eq, List.getElem?_append_left (by rw [M11p_len]; exact hi)]
  unfold M11p
  rw [List.getElem?_set_ne (Ne.symm hJ), List.getElem?_set_ne (Ne.symm hH), List.getElem?_set_ne (Ne.symm h0)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma getB2 (k i : ℕ) (hi : i < aT11 k) (h0 : i ≠ 0) (hH : i ≠ aH) (hJ : i ≠ aJ k) :
    (paux2_11 k)[i]? = (prog55 k)[i]? := by
  unfold paux2_11; rw [List.getElem?_set_ne (Ne.symm hJ), get11 k i hi h0 hH hJ]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma prog11_len (k : ℕ) : aT11 k ≤ (prog11 k).length := by
  rw [prog11_eq, List.length_append, M11p_len]; omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma prog11_get_mod (k : ℕ) :
    (prog11 k)[0]? = some (.core (.pjle 0 0 (aT11 k))) ∧
    (prog11 k)[aH]? = some (.core (.pjle 0 0 (aI11 k))) ∧
    (prog11 k)[aJ k]? = some (.core (.pjle 0 0 (aU11 k))) := by
  have hl : (prog55 k).length = aT11 k := rfl
  have h1 : 0 < aT11 k := by have := aJ_lt_aT11 k; omega
  have h2 := aJ_lt_aT11 k
  have h3 := aH_lt_aJ k
  refine ⟨?_, ?_, ?_⟩
  · rw [prog11_eq, List.getElem?_append_left (by rw [M11p_len]; exact h1)]
    unfold M11p
    rw [List.getElem?_set_ne (by have := aH_gt k; omega), List.getElem?_set_ne (by have := aH_gt k; omega),
      List.getElem?_set_self (by rw [hl]; exact h1)]
  · rw [prog11_eq, List.getElem?_append_left (by rw [M11p_len]; omega)]
    unfold M11p
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hl]; omega)]
  · rw [prog11_eq, List.getElem?_append_left (by rw [M11p_len]; omega)]
    unfold M11p
    rw [List.getElem?_set_self (by simp [hl]; omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma paux2_11_halt (k : ℕ) : (paux2_11 k)[aJ k]? = some (.halt 12) := by
  unfold paux2_11; rw [List.getElem?_set_self (by have := prog11_len k; have := aJ_lt_aT11 k; omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma paux2_11_round (k : ℕ) : RoundPlaced13 (paux2_11 k) k := by
  have RP := roundPlaced55 k
  have h1 := aJ_lt_aT11 k; have h2 := aH_lt_aJ k
  have hR : aR + (RPre k).len = aCoin k := rfl
  have hC : aCoin k + 6 = aPost k := rfl
  have hP : aPost k + RPostX.len = aJ k := rfl
  refine ⟨placed_transfer RP.pre fun i hi => ?_, placed_transfer RP.coin fun i hi => ?_,
    placed_transfer RP.post fun i hi => ?_, paux2_11_halt k⟩
  · rw [Stmt2.comp_length] at hi
    rw [getB2 k _ (by omega) (by unfold aR; omega) (by unfold aR; omega) (by omega)]
  · have hl : (coinCode (aCoin k)).length = 6 := rfl
    rw [hl] at hi
    rw [getB2 k _ (by omega) (by unfold aCoin aR at *; omega) (by unfold aCoin aR at *; omega) (by omega)]
  · rw [Stmt2.comp_length] at hi
    rw [getB2 k _ (by omega) (by unfold aPost aCoin aR at *; omega) (by unfold aPost aCoin aR at *; omega)
      (by omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma T11_spec {g ε : ℝ} (hε : 0 < ε) (hg : ε < g) :
    (∀ j < T11 g ε, (2 : ℝ) ^ j * ε < g) ∧ g ≤ (2 : ℝ) ^ (T11 g ε) * ε := by
  have hg0 : 0 < g := by linarith
  have hpos : 0 < g / ε := div_pos hg0 hε
  constructor
  · intro j hj
    have h1 : (j : ℝ) < Real.logb 2 (g / ε) := Nat.lt_ceil.1 hj
    have h2 : (2 : ℝ) ^ (j : ℝ) < 2 ^ Real.logb 2 (g / ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at h2
    rw [lt_div_iff₀ hε] at h2; linarith
  · have h1 : Real.logb 2 (g / ε) ≤ (T11 g ε : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) ^ Real.logb 2 (g / ε) ≤ 2 ^ (T11 g ε : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at h2
    rw [div_le_iff₀ hε] at h2; linarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma ffin11_zero (lam : Pauli n × Pauli n → ℂ) (ε : ℝ) (s : MState) (h : s.output = none) :
    ffin11 n k lam ε s = 0 := by
  unfold ffin11; rw [if_neg]; rintro ⟨h1, -⟩; unfold Halted at h1; rw [h] at h1; simp at h1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma it11_succ (d : ℕ) (g t : ℝ) (el : Idx n k → ℂ) (ex : ℕ → Idx n k → ℂ) (j : ℕ) :
    it11 n k d g t el ex (j + 1) = step11 k g d j t (ex j) el (it11 n k d g t el ex j) := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma it11_congr (d : ℕ) (g t : ℝ) (el : Idx n k → ℂ) (ex ex' : ℕ → Idx n k → ℂ) (j : ℕ)
    (h : ∀ i < j, ex' i = ex i) : ∀ i ≤ j, it11 n k d g t el ex' i = it11 n k d g t el ex i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih => intro hi; rw [it11_succ, it11_succ, ih (by omega), h i (by omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma el_round {hn : 1 ≤ n} {Prm : RParams} {g : ℝ} {d : ℕ} {el : Idx n k → ℂ} {D0 : List ℝ} {j : ℕ}
    {x : Idx n k → ℂ} {V : MState} (hD : DInv11 hn Prm g d el D0 j x V) (jr : ℕ) (hjr : jr < Kc k n)
    (hv : validD k (Dseq k n jr)) (a : Idx n k) (hQ : pairOf n k (Dseq k n jr) = a.1) :
    el a = Ehat k V jr := by
  have h : isIdxD k (Dseq k n jr) := by
    by_contra h
    have := pair_one_zero hn jr hv h
    rw [hQ] at this
    exact a.2.1 this
  have e := hD.el jr hjr h
  have ea : idxOf hn jr h = a := Subtype.ext hQ
  rw [ea] at e
  rw [← e]
  unfold elOf rdC Ehat
  apply Complex.ext <;> simp [show recA k (V.core.ptrs 12) jr + 1 + 1 = recA k (V.core.ptrs 12) jr + 2 by ring]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma c0K11_pos (hk : 1 ≤ k) : 0 < c0K11 k := Urs.c0K_pos k hk
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma one_le_C1K11 (hk : 1 ≤ k) : 1 ≤ C1K11 k := Urs.one_le_C1K k hk
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma k_c0K11 (hk : 1 ≤ k) : (k : ℝ) * c0K11 k ≤ 1 / 36 := by
  have h : c0K11 k ≤ 1 / (36 * k) := min_le_right _ _
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ (by positivity)] at h
  linarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma teta11 (hk : 1 ≤ k) (g ε : ℝ) (hg : 0 < g) (d : ℕ) (hd : 1 ≤ d) :
    c0K11 k / g * eta11 k g ε d = (1 / 2) ^ T11 g ε / (d * C1K11 k) := by
  have hc0 := c0K11_pos hk
  have hC1 := one_le_C1K11 hk
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold eta11
  field_simp
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
open Classical in
set_option maxHeartbeats 16000000 in
theorem rounds_prob11 (hn : 1 ≤ n) (hk : 1 ≤ k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam)
    (hloc : IsKLocal k lam) (hB1 : b1Norm lam ≤ g) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ApproxDegLe (ε / (100 * 16 ^ k)) lam d)
    (h : 0 < (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) h v0 ≤ Cr)
    (el : Idx n k → ℂ)
    (hel : ‖el - expVec (c0K11 k / g) (toIdx lam)‖ ≤ c0K11 k / g * eta11 k g ε d)
    (D0 : List ℝ) (evo : ℝ → Super (Qubits n) (Qubits n)) :
    ∀ r j, j + r = T11 g ε → 1 ≤ r → ∀ ex : ℕ → Idx n k → ℂ,
      (∀ i < j, b1Norm (ext (it11 n k d g (c0K11 k / g) el ex i)) ≤ 2 * g →
        ‖ex i - expVec (c0K11 k / g) (it11 n k d g (c0K11 k / g) el ex i)‖ ≤ c0K11 k / g * eta11 k g ε d) →
      ∀ V, DInv11 hn (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) g d el D0 j
          (it11 n k d g (c0K11 k / g) el ex j) V →
      ENNReal.ofReal (1 - r * (Kc k n * (4 * Real.exp (-((3 * (c0K11 k / g * eta11 k g ε d) / 8) ^ 2 *
          (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).m / 48))))) ≤
        wexp (prog11 k) n evo (r * Br11 k n Cr) V (ffin11 n k lam ε) := by
  set T := T11 g ε with hTdef
  set t := c0K11 k / g with htdef
  set η := eta11 k g ε d with hηdef
  set Prm := prmOf k n T t η δ with hPrm
  obtain ⟨d0⟩ := idx_nonempty (n := n) k hk hn
  have hc0 := c0K11_pos hk
  have hC1 := one_le_C1K11 hk
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht : 0 < t := by rw [htdef]; positivity
  have htηe : t * η = (1 / 2) ^ T / (d * C1K11 k) := teta11 hk g ε hg d hd
  have htη : 0 < t * η := by rw [htηe]; positivity
  have htη1 : t * η ≤ 1 := by
    rw [htηe, div_le_one (by positivity)]
    have : (1 / 2 : ℝ) ^ T ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hθ : t * η ≤ ε / (C1K11 k * g * d) := by
    rw [htηe, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 := (T11_spec hε hεg).2
    have h3 : (1 / 2 : ℝ) ^ T * g ≤ ε := by
      calc (1 / 2 : ℝ) ^ T * g ≤ (1 / 2) ^ T * (2 ^ T * ε) := by gcongr
        _ = ε := by rw [← mul_assoc, ← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ T * (C1K11 k * g * d) = ((1 / 2) ^ T * g) * (C1K11 k * d) := by ring
      _ ≤ ε * (C1K11 k * d) := by gcongr
      _ = ε * (d * C1K11 k) := by ring
  have hm := m_pos k n T hn t η δ htη hδ hδ1
  have hd' : 0 < Prm.delta := hδ
  have ht' : 0 < Prm.t := ht
  set e : ℝ := 3 * (t * η) / 8
  set q : ℝ := Kc k n * (4 * Real.exp (-(e ^ 2 * Prm.m / 48))) with hq
  have hq0 : 0 ≤ q := by positivity
  have hbud : 2 * e + 4 * (3 / 4 : ℝ) ^ (Prm.Gam h + 1) + t * η / 8 ≤ Prm.t * η := budget k n T t η δ htη
  set f := ffin11 n k lam ε with hf
  have hfz : ∀ s, s.output = none → f s = 0 := ffin11_zero lam ε
  have hT : Prm.T = (T : ℤ) := rfl
  have hPt : Prm.t = t := rfl
  have hsm : ∀ x : Idx n k → ℂ, b1Norm (ext x) ≤ 2 * g →
      8 / 3 * (8 / 7 * (2 * b1Norm (ext x))) * k * Prm.t ≤ 3 / 4 := by
    intro x hx
    have hkc := k_c0K11 hk
    have hkt : 0 ≤ (k : ℝ) * t := by positivity
    calc 8 / 3 * (8 / 7 * (2 * b1Norm (ext x))) * k * Prm.t = 128 / 21 * b1Norm (ext x) * (k * t) := by
          show _ = _; simp only [hPrm, prmOf]; ring
      _ ≤ 128 / 21 * (2 * g) * (k * t) := by gcongr
      _ = 256 / 21 * (k * c0K11 k) := by rw [htdef]; field_simp; ring
      _ ≤ 256 / 21 * (1 / 36) := by gcongr
      _ ≤ 3 / 4 := by norm_num
  intro r
  induction r with
  | zero => intro j _ h1; omega
  | succ r ih =>
    intro j hjr _ ex hacc V hD
    set x := it11 n k d g t el ex j with hx
    set m := updCost11 k (Kc k n) + 3 + r * Br11 k n Cr with hmdef
    obtain ⟨G, U, C, hw, -, hUf, hacc5⟩ := round_step13 (paux2_11_round k) (evo := evo) hn hk d0 x Prm h hd'
      hm ht' V hD.pc hD.out hD.C hD.val Cr Cr hN le_rfl
      (simG (n := n) (evo := evo) (prog11 k) (aJ k) (aU11 k) m f)
    have hsim := sim_wexp (n := n) (evo := evo) (prog11 k) (aJ k) 12 (aU11 k) (prog11_get_mod k).2.2 f hfz m Cr V
      hD.out
    have hsplit : (r + 1) * Br11 k n Cr = Cr + m := by rw [hmdef]; unfold Br11; ring
    have hjT : j < T := by omega
    obtain ⟨Bad, hbad, hgood⟩ : ∃ Bad : (Fin G → Fin 2) → Prop,
        ∑ b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G * (if Bad b then (1 : ℝ) else 0) ≤ q ∧
        ∀ b, ¬ Bad b → b1Norm (ext x) ≤ 2 * g → ∀ a : Idx n k, ∃ jr < Kc k n, validD k (Dseq k n jr) ∧
          pairOf n k (Dseq k n jr) = a.1 ∧
          ‖decode n k (U b) a.1 * Prm.t - (expVec Prm.t x a - Ehat k V jr)‖ ≤
            2 * e + 4 * (3 / 4) ^ (Prm.Gam h + 1) := by
      by_cases hsx : b1Norm (ext x) ≤ 2 * g
      · obtain ⟨Bad, hb, hg'⟩ := hacc5 e (by positivity) (by show 3 * (t * η) / 8 ≤ 12; linarith) (hsm x hsx)
        exact ⟨Bad, hb, fun b hb' _ => hg' b hb'⟩
      · refine ⟨fun _ => False, ?_, fun b _ hx => absurd hx hsx⟩
        simp only [if_false, mul_zero, Finset.sum_const_zero]
        exact hq0
    
    have hpt : ∀ b, ENNReal.ofReal (((1 : ℝ) / 2) ^ G * (if Bad b then 0 else 1 - r * q)) ≤
        (1 / 2) ^ G * simG (n := n) (evo := evo) (prog11 k) (aJ k) (aU11 k) m f (U b) := by
      intro b
      obtain ⟨u1, u2, u3, u4, u5, -, u7, u8, u9⟩ := hUf b
      have hRF : RFacts (n := n) (k := k) Prm V (U b) := ⟨u1, u2, u3, u4, u5, u7, u8, u9⟩
      by_cases hB : Bad b
      · simp [hB]
      rw [if_neg hB, ENNReal.ofReal_mul (by positivity), ← ennreal_half_pow]
      gcongr
      have hS : simG (n := n) (evo := evo) (prog11 k) (aJ k) (aU11 k) m f (U b) =
          wexp (prog11 k) n evo m (resume (aU11 k) (U b)) f := by
        unfold simG; rw [if_pos ⟨by rw [u2]; rfl, u3⟩]
      rw [hS]
      obtain ⟨Fb, hFb⟩ : ∃ Fb : Idx n k → ℂ, Fb = fun a => (Prm.t : ℂ) * decode n k (U b) a.1 + el a :=
        ⟨_, rfl⟩
      set ex' := Function.update ex j Fb with hex'
      have hcon : ∀ i ≤ j, it11 n k d g t el ex' i = it11 n k d g t el ex i :=
        it11_congr d g t el ex ex' j (fun i hi => by rw [hex', Function.update_of_ne (by omega)])
      have hnext : it11 n k d g t el ex' (j + 1) = step11 k g d j Prm.t Fb el x := by
        rw [it11_succ, hcon j le_rfl, hex', Function.update_self]; rfl
      have hacc' : ∀ i < j + 1, b1Norm (ext (it11 n k d g t el ex' i)) ≤ 2 * g →
          ‖ex' i - expVec t (it11 n k d g t el ex' i)‖ ≤ t * η := by
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · rw [hcon i hi.le, hex', Function.update_of_ne (by omega)]; exact hacc i hi
        · subst hi
          rw [hcon i le_rfl, hex', Function.update_self]
          intro hxb
          rw [pi_norm_le_iff_of_nonneg htη.le]
          intro a
          obtain ⟨jr, hjr, hv, hQ, hdd⟩ := hgood b hB hxb a
          have hela := el_round hD jr hjr hv a hQ
          have e1 : (Fb - expVec t x) a = decode n k (U b) a.1 * Prm.t - (expVec Prm.t x a - Ehat k V jr) := by
            rw [Pi.sub_apply, hFb]; simp only; rw [hela, hPt]; ring
          rw [e1]
          rw [hPt] at hbud
          linarith
      obtain ⟨mb, ub, db, hmb, hcase⟩ := post_round11 (prog11_placed k) hn hk Prm g d el D0 T hT j hjT hg.le
        x V hD (U b) hRF Fb hFb
      rw [← hnext] at hcase
      obtain ⟨M', hM'⟩ : ∃ M', m = M' + mb := ⟨m - mb, by omega⟩
      rw [hM', db.wexp]
      rcases hcase with ⟨hlt, hD'⟩ | ⟨heq, hpc, hout, -, hdec⟩
      ·
        have hr1 : 1 ≤ r := by omega
        have := ih (j + 1) (by omega) hr1 ex' hacc' ub hD'
        refine this.trans (wexp_mono (prog11 k) f hfz ub (by omega))
      ·
        have hr0 : r = 0 := by omega
        subst hr0
        obtain ⟨M'', rfl⟩ : ∃ M'', M' = M'' + 1 := ⟨M' - 1, by omega⟩
        have hb := branches_halt (P := prog11 k) (n := n) (evo := evo) (s := ub) (a := 12)
          (by rw [hpc]; exact (prog11_placed k).hf) hout
        rw [wexp_det hb, wexp_halted (by unfold Halted haltSt; rfl)]
        have hfin := Urs.alg4Kc k hk n g ε hg hε hεg lam hlam hloc hB1 d hd hdeg (t * η) htη.le hθ el ex' hel
          (fun i hi => hacc' i (by rw [heq]; exact hi))
        have hdl : decodeLindblad n k (haltSt ub 12) = ext (it11 n k d g t el ex' T) := by
          funext Q; rw [hdec Q, heq]
        rw [hf, ffin11, if_pos ⟨by unfold Halted haltSt; rfl, by rw [hdl]; exact hfin.1,
          fun Q => by rw [hdl]; exact hfin.2 Q⟩]
        simp
    
    have hmain : ENNReal.ofReal (1 - ((r + 1 : ℕ) : ℝ) * q) ≤ ∑ b : Fin G → Fin 2,
        ENNReal.ofReal (((1 : ℝ) / 2) ^ G * (if Bad b then 0 else 1 - r * q)) := by
      by_cases hc : 1 - ((r + 1 : ℕ) : ℝ) * q ≤ 0
      · rw [ENNReal.ofReal_of_nonpos hc]; exact bot_le
      push Not at hc
      have hc' : 0 ≤ 1 - (r : ℝ) * q := by push_cast at hc; nlinarith
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by split_ifs <;> positivity)]
      apply ENNReal.ofReal_le_ofReal
      have e1 : ∑ b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G * (if Bad b then 0 else 1 - r * q) =
          (1 - r * q) * (1 - ∑ b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G * (if Bad b then (1 : ℝ) else 0)) := by
        have hs := sum_half G
        have e2 : ∀ b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G * (if Bad b then 0 else 1 - r * q) =
            (1 - r * q) * ((1 : ℝ) / 2) ^ G - (1 - r * q) * (((1 : ℝ) / 2) ^ G * (if Bad b then (1 : ℝ) else 0)) := by
          intro b; split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun b _ => e2 b), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]
        ring
      rw [e1]
      have : (1 - r * q) * (1 - q) ≤ (1 - r * q) * (1 - ∑ b : Fin G → Fin 2, ((1 : ℝ) / 2) ^ G *
          (if Bad b then (1 : ℝ) else 0)) := mul_le_mul_of_nonneg_left (sub_le_sub_left hbad 1) hc'
      push_cast
      have h3 : 0 ≤ (r : ℝ) * q * q := by positivity
      nlinarith
    rw [hsplit]
    refine le_trans ?_ hsim
    show _ ≤ wexp (paux2_11 k) n evo Cr V _
    rw [hw]
    exact hmain.trans (Finset.sum_le_sum (fun b _ => hpt b))
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.add {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.mul {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.div {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
open Classical in
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam)
    (hloc : IsKLocal k lam) (hB1 : b1Norm lam ≤ g) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ApproxDegLe (ε / (100 * 16 ^ k)) lam d)
    (h : 0 < (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) h v0 ≤ Cr)
    (el : Idx n k → ℂ)
    (hel : ‖el - expVec (c0K11 k / g) (toIdx lam)‖ ≤ c0K11 k / g * eta11 k g ε d)
    (D0 : List ℝ) (evo : ℝ → Super (Qubits n) (Qubits n)),
    ∀ r j, j + r = T11 g ε → 1 ≤ r → ∀ ex : ℕ → Idx n k → ℂ,
      (∀ i < j, b1Norm (ext (it11 n k d g (c0K11 k / g) el ex i)) ≤ 2 * g →
        ‖ex i - expVec (c0K11 k / g) (it11 n k d g (c0K11 k / g) el ex i)‖ ≤ c0K11 k / g * eta11 k g ε d) →
      ∀ V, DInv11 hn (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) g d el D0 j
          (it11 n k d g (c0K11 k / g) el ex j) V →
      ENNReal.ofReal (1 - r * (Kc k n * (4 * Real.exp (-((3 * (c0K11 k / g * eta11 k g ε d) / 8) ^ 2 *
          (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).m / 48))))) ≤
        wexp (prog11 k) n evo (r * Br11 k n Cr) V (ffin11 n k lam ε) :=
  @LindbladStructLearn.Mach.M11.rounds_prob11
end LindbladStructLearn.Mach.M11
