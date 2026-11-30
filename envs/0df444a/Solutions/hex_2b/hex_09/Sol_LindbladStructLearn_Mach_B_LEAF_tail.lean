-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.LEAF_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:02:37.004967+00:00
-- url     : https://prove2.me/submissions/6214d8b6-f03a-40b0-8a25-6a30740319ef

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_cb.hex_53.Thm_LindbladStructLearn_Mach_B_MOB_run

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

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
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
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
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_le {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c c' : ℕ}
    (h : Runs b (ains i s) Q c) (hc : c + 1 ≤ c') : Runs (.seq (.ins i) b) s Q c' :=
  (Runs.ins_seq hp h).mono (fun _ h => h) hc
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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.mono {X : Op (Qubits n)} {m m' : ℕ} {B B' : ℝ} (h : PB X m B) (hm : m ≤ m') (hB : B ≤ B') :
    PB X m' B' := by
  obtain ⟨c, hX, hb, hs⟩ := h
  exact ⟨c, hX, hb.trans hB, fun R hR => (hs R hR).trans hm⟩
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma cAt_congr {m1 m2 : ℤ → ℝ} {a : ℤ} (h0 : m1 a = m2 a) (h1 : m1 (a + 1) = m2 (a + 1)) :
    cAt m1 a = cAt m2 a := by simp [cAt, h0, h1]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CSu_noLoop : CSu.NoLoop := by simp [CSu, NEG, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CSu_steps (y : MState) : CSu.steps y ≤ 13 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [CSu, NEG, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CSu_fin (y : MState) (h10 : y.core.ptrs 10 = 0) (h601 : y.core.regs 601 = 0) :
    let u := CSu.fin y
    let a := y.intMem (y.core.ptrs 682)
    let b := y.intMem (y.core.ptrs 683)
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 682 → q ≠ 683 → q ≠ 684 → q ≠ 685 → q ≠ 686 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 682 = y.core.ptrs 682 + 1 ∧ u.core.ptrs 683 = y.core.ptrs 683 + 1 ∧
    u.core.ptrs 686 = y.core.ptrs 686 + 1 ∧
    (∀ q, q ≠ 610 → u.core.regs q = y.core.regs q) ∧
    u.core.regs 610 = if 0 < a ∧ 0 < b ∧ a ≠ b then -y.core.regs 610 else y.core.regs 610 := by
  intro u a b
  have ha' : y.intMem (y.core.ptrs 682) = a := rfl
  have hb' : y.intMem (y.core.ptrs 683) = b := rfl
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;> by_cases hab : a ≤ b <;> by_cases hba : b ≤ a <;>
    refine ⟨?_, ?_, ?_, ?_, fun q h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_, fun q h1 => ?_, ?_⟩ <;>
    simp [u, CSu, NEG, sq, Stmt2.fin, Function.update_apply, *] <;>
    first | omega | (intro h; subst h; rfl)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma csR_succ (a b : ℕ → ℤ) (x : ℕ) :
    csR a b (x + 1) = if 0 < a x ∧ 0 < b x ∧ a x ≠ b x then -csR a b x else csR a b x := by
  unfold csR; rw [List.range_succ, List.foldl_append]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma csR_zero (a b : ℕ → ℤ) : csR a b 0 = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CSj_run (y : MState) (nU : ℕ) (h605 : y.core.ptrs 605 = nU) (h10 : y.core.ptrs 10 = 0)
    (h601r : y.core.regs 601 = 0) :
    Runs CSj y (fun u => u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ≠ 682 → q ≠ 683 → q ≠ 684 → q ≠ 685 → q ≠ 686 → q ≠ 688 → q ≠ 689 → q ≠ 690 →
        u.core.ptrs q = y.core.ptrs q) ∧
      u.core.ptrs 688 = y.core.ptrs 688 + nU ∧ u.core.ptrs 689 = y.core.ptrs 689 + 1 ∧
      u.core.ptrs 690 = y.core.ptrs 690 + 1 ∧
      (∀ q, q ≠ 610 → u.core.regs q = y.core.regs q) ∧
      u.core.mem = Function.update y.core.mem (y.core.ptrs 689)
        (csR (fun x => y.intMem (y.core.ptrs 687 + x)) (fun x => y.intMem (y.core.ptrs 688 + x)) nU))
      (nU * 15 + 9) := by
  unfold CSj; simp only [sq]
  refine Runs.ins_le (i := .core (.const 610 1)) trivial ?_ (c := 3 + (nU * (13 + 2) + 1) + 4) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 682 687)) trivial ?_ (c := 2 + (nU * (13 + 2) + 1) + 4) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 683 688)) trivial ?_ (c := 1 + (nU * (13 + 2) + 1) + 4) (by omega)
  refine Runs.ins_le (i := .core (.pset 686 0)) trivial ?_ (c := (nU * (13 + 2) + 1) + 4) (by omega)
  let A : ℕ → ℤ := fun x => y.intMem (y.core.ptrs 687 + x)
  let B : ℕ → ℤ := fun x => y.intMem (y.core.ptrs 688 + x)
  let Inv : ℕ → MState → Prop := fun x t => t.intMem = y.intMem ∧ t.core.mem = y.core.mem ∧
    t.output = y.output ∧ t.durations = y.durations ∧
    (∀ q, q ≠ 682 → q ≠ 683 → q ≠ 684 → q ≠ 685 → q ≠ 686 → t.core.ptrs q = y.core.ptrs q) ∧
    t.core.ptrs 682 = y.core.ptrs 687 + x ∧ t.core.ptrs 683 = y.core.ptrs 688 + x ∧ t.core.ptrs 686 = x ∧
    (∀ q, q ≠ 610 → t.core.regs q = y.core.regs q) ∧ t.core.regs 610 = csR A B x
  have h0 : Inv 0 (ains (.core (.pset 686 0)) (ains (.core (.pcopy 683 688)) (ains (.core (.pcopy 682 687))
      (ains (.core (.const 610 1)) y)))) := by
    refine ⟨rfl, rfl, rfl, rfl, fun q h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_, fun q h1 => ?_, ?_⟩ <;>
      simp [Function.update_apply, *, csR_zero]
  refine Runs.seq_le (Runs.forLoop (x := 605) (y := 686) (b := CSu) Inv nU 13
    (fun x t ht => ⟨by rw [ht.2.2.2.2.1 605 (by decide) (by decide) (by decide) (by decide) (by decide), h605],
      ht.2.2.2.2.2.2.2.1⟩)
    (fun x hx t ht => ?_) _ h0) (fun u hu => ?_) (c2 := 4) le_rfl
  · obtain ⟨ti, tm, tO, td, tp, t682, t683, t686, tr, t610⟩ := ht
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := CSu_fin (tick t)
      (by rw [tick_ptrs, tp 10 (by decide) (by decide) (by decide) (by decide) (by decide), h10])
      (by rw [tick_regs, tr 601 (by decide), h601r])
    refine Runs.of_fin CSu_noLoop ?_ (CSu_steps _)
    show Inv (x + 1) (CSu.fin (tick t))
    refine ⟨by rw [c1]; exact ti, by rw [c2]; exact tm, by rw [c3]; exact tO, by rw [c4]; exact td,
      fun q h1 h2 h3 h4 h5 => by rw [c5 q h1 h2 h3 h4 h5]; exact tp q h1 h2 h3 h4 h5, ?_, ?_, ?_,
      fun q h1 => by rw [c9 q h1]; exact tr q h1, ?_⟩
    · rw [c6, tick_ptrs, t682]; push_cast; ring
    · rw [c7, tick_ptrs, t683]; push_cast; ring
    · rw [c8, tick_ptrs, t686]; push_cast; ring
    · rw [c10, csR_succ]
      simp only [tick_ptrs, tick_regs, tick_intMem, t682, t683, ti, t610]
      rfl
  · obtain ⟨sT, ⟨ti, tm, tO, td, tp, t682, t683, t686, tr, t610⟩, rfl⟩ := hu
    refine Runs.ins_le (i := .core (.store 689 610)) trivial ?_ (c := 3) (by omega)
    refine Runs.ins_le (i := .core (.pinc 689)) trivial ?_ (c := 2) (by omega)
    refine Runs.ins_le (i := .pointerAdd 688 688 605) trivial ?_ (c := 1) (by omega)
    refine Runs.ins (i := .core (.pinc 690)) trivial ?_
    have p689 := tp 689 (by decide) (by decide) (by decide) (by decide) (by decide)
    have p688 := tp 688 (by decide) (by decide) (by decide) (by decide) (by decide)
    have p690 := tp 690 (by decide) (by decide) (by decide) (by decide) (by decide)
    have p605 := tp 605 (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨?_, ?_, ?_, fun q h1 h2 h3 h4 h5 h6 h7 h8 => ?_, ?_, ?_, ?_, fun q h1 => ?_, ?_⟩ <;>
      simp [Function.update_apply, *] <;> rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CSi_run (y : MState) (l nU i : ℕ) (LT CS : ℤ) (h601 : y.core.ptrs 601 = l) (h605 : y.core.ptrs 605 = nU)
    (h631 : y.core.ptrs 631 = LT) (h687 : y.core.ptrs 687 = LT + i * nU) (h689 : y.core.ptrs 689 = CS + i * l)
    (h10 : y.core.ptrs 10 = 0) (h601r : y.core.regs 601 = 0) :
    Runs CSi y (fun u => u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ∉ CSp → u.core.ptrs q = y.core.ptrs q) ∧
      u.core.ptrs 687 = LT + (i + 1) * nU ∧ u.core.ptrs 689 = CS + (i + 1) * l ∧
      u.core.ptrs 691 = y.core.ptrs 691 + 1 ∧
      (∀ q, q ≠ 610 → u.core.regs q = y.core.regs q) ∧
      (∀ a, (a < CS + i * l ∨ CS + (i + 1) * l ≤ a) → u.core.mem a = y.core.mem a) ∧
      ∀ j < l, u.core.mem (CS + i * l + j) =
        csR (fun x => y.intMem (LT + i * nU + x)) (fun x => y.intMem (LT + j * nU + x)) nU)
      (l * (nU * 15 + 11) + 5) := by
  unfold CSi; simp only [sq]
  refine Runs.ins_le (i := .core (.pcopy 688 631)) trivial ?_ (c := 1 + (l * (nU * 15 + 9 + 2) + 1) + 2) (by nlinarith)
  refine Runs.ins_le (i := .core (.pset 690 0)) trivial ?_ (c := (l * (nU * 15 + 9 + 2) + 1) + 2) (by omega)
  let Inv : ℕ → MState → Prop := fun j t => t.intMem = y.intMem ∧ t.output = y.output ∧
    t.durations = y.durations ∧
    (∀ q, q ≠ 682 → q ≠ 683 → q ≠ 684 → q ≠ 685 → q ≠ 686 → q ≠ 688 → q ≠ 689 → q ≠ 690 →
      t.core.ptrs q = y.core.ptrs q) ∧
    t.core.ptrs 688 = LT + j * nU ∧ t.core.ptrs 689 = CS + i * l + j ∧ t.core.ptrs 690 = j ∧
    (∀ q, q ≠ 610 → t.core.regs q = y.core.regs q) ∧
    (∀ a, (a < CS + i * l ∨ CS + i * l + j ≤ a) → t.core.mem a = y.core.mem a) ∧
    ∀ j' < j, t.core.mem (CS + i * l + j') =
      csR (fun x => y.intMem (LT + i * nU + x)) (fun x => y.intMem (LT + j' * nU + x)) nU
  have h0 : Inv 0 (ains (.core (.pset 690 0)) (ains (.core (.pcopy 688 631)) y)) := by
    refine ⟨rfl, rfl, rfl, fun q h1 h2 h3 h4 h5 h6 h7 h8 => ?_, ?_, ?_, ?_, fun q h1 => ?_, fun a _ => ?_,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩ <;> simp [Function.update_apply, *]
  refine Runs.seq_le (Runs.forLoop (x := 601) (y := 690) (b := CSj) Inv l (nU * 15 + 9)
    (fun j t ht => ⟨by rw [ht.2.2.2.1 601 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h601], ht.2.2.2.2.2.2.1⟩)
    (fun j hj t ht => ?_) _ h0) (fun u hu => ?_) (c2 := 2) le_rfl
  · obtain ⟨ti, tO, td, tp, t688, t689, t690, tr, tm, tv⟩ := ht
    have t605 := tp 605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have t687 := tp 687 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have t10 := tp 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine (CSj_run (tick t) nU (by rw [tick_ptrs, t605, h605]) (by rw [tick_ptrs, t10, h10])
      (by rw [tick_regs, tr 601 (by decide), h601r])).mono (fun u hu => ?_) le_rfl
    show Inv (j + 1) u
    obtain ⟨ui, uO, ud, up, u688, u689, u690, ur, um⟩ := hu
    simp only [tick_ptrs, tick_mem, tick_intMem, tick_regs] at up u688 u689 u690 ur um
    have hjl : (j : ℤ) < l := by exact_mod_cast hj
    refine ⟨by rw [ui]; exact ti, by rw [uO]; exact tO, by rw [ud]; exact td,
      fun q h1 h2 h3 h4 h5 h6 h7 h8 => by rw [up q h1 h2 h3 h4 h5 h6 h7 h8]; exact tp q h1 h2 h3 h4 h5 h6 h7 h8,
      ?_, ?_, ?_, fun q h1 => by rw [ur q h1]; exact tr q h1, fun a ha => ?_, fun j' hj' => ?_⟩
    · rw [u688, t688]; push_cast; ring
    · rw [u689, t689]; push_cast; ring
    · rw [u690, t690]; push_cast; ring
    · rw [um, t689, Function.update_apply, if_neg (by push_cast at ha ⊢; omega)]
      exact tm a (by push_cast at ha ⊢; omega)
    · rw [um, t689, Function.update_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
      · have hj'' : (j' : ℤ) < j := by exact_mod_cast hj'
        rw [if_neg (by omega)]; exact tv j' hj'
      · rw [if_pos rfl, t687, h687, t688, ti]
  · obtain ⟨sT, ⟨ti, tO, td, tp, t688, t689, t690, tr, tm, tv⟩, rfl⟩ := hu
    refine Runs.ins_le (i := .pointerAdd 687 687 605) trivial ?_ (c := 1) (by omega)
    refine Runs.ins (i := .core (.pinc 691)) trivial ?_
    have t605 := tp 605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have t687 := tp 687 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have t691 := tp 691 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨by simp [ti], by simp [tO], by simp [td], fun q hq => ?_, ?_, ?_, ?_, fun q h1 => ?_,
      fun a ha => ?_, fun j hj => ?_⟩
    · simp only [CSp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hq
      simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, tp q a1 a2 a3 a4 a5 a7 a8 a9]
    · simp [Function.update_apply, t687, t605, h687, h605]; ring
    · simp [t689]; ring
    · simp [Function.update_apply, t691]
    · simp [tr q h1]
    · simp only [tick_eq, ains_padd, ains_pinc]
      refine tm a ?_
      rcases ha with h | h
      · exact Or.inl h
      · right; push_cast at h; linarith
    · simp only [tick_eq, ains_padd, ains_pinc]
      exact tv j hj
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem CSB_run (s : MState) (l nU : ℕ) (LT CS : ℤ) (h601 : s.core.ptrs 601 = l) (h605 : s.core.ptrs 605 = nU)
    (h631 : s.core.ptrs 631 = LT) (h678 : s.core.ptrs 678 = CS) (h10 : s.core.ptrs 10 = 0)
    (h601r : s.core.regs 601 = 0) :
    Runs CSB s (fun u => u.intMem = s.intMem ∧ u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ CSp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ≠ 610 → u.core.regs q = s.core.regs q) ∧
      (∀ a, (a < CS ∨ CS + l * l ≤ a) → u.core.mem a = s.core.mem a) ∧
      ∀ i < l, ∀ j < l, u.core.mem (CS + i * l + j) =
        csR (fun x => s.intMem (LT + i * nU + x)) (fun x => s.intMem (LT + j * nU + x)) nU)
      (l * (l * (nU * 15 + 12) + 8) + 8) := by
  unfold CSB; simp only [sq]
  refine Runs.ins_le (i := .core (.pcopy 687 631)) trivial ?_ (c := 2 + (l * (l * (nU * 15 + 11) + 5 + 2) + 1))
    (by nlinarith)
  refine Runs.ins_le (i := .core (.pset 691 0)) trivial ?_ (c := 1 + (l * (l * (nU * 15 + 11) + 5 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 689 678)) trivial ?_ (c := (l * (l * (nU * 15 + 11) + 5 + 2) + 1)) (by omega)
  let Inv : ℕ → MState → Prop := fun i t => t.intMem = s.intMem ∧ t.output = s.output ∧
    t.durations = s.durations ∧ (∀ q, q ∉ CSp → t.core.ptrs q = s.core.ptrs q) ∧
    t.core.ptrs 687 = LT + i * nU ∧ t.core.ptrs 689 = CS + i * l ∧ t.core.ptrs 691 = i ∧
    (∀ q, q ≠ 610 → t.core.regs q = s.core.regs q) ∧
    (∀ a, (a < CS ∨ CS + i * l ≤ a) → t.core.mem a = s.core.mem a) ∧
    ∀ i' < i, ∀ j < l, t.core.mem (CS + i' * l + j) =
      csR (fun x => s.intMem (LT + i' * nU + x)) (fun x => s.intMem (LT + j * nU + x)) nU
  have h0 : Inv 0 (ains (.core (.pcopy 689 678)) (ains (.core (.pset 691 0)) (ains (.core (.pcopy 687 631)) s))) := by
    refine ⟨rfl, rfl, rfl, fun q hq => ?_, ?_, ?_, ?_, fun q h1 => ?_, fun a _ => ?_,
      fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩
    · simp only [CSp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hq
      simp [Function.update_apply, a6, a8, a10]
    all_goals simp [Function.update_apply, *]
  refine Runs.forLoop (x := 601) (y := 691) (b := CSi) Inv l (l * (nU * 15 + 11) + 5)
    (fun i t ht => ⟨by rw [ht.2.2.2.1 601 (by decide), h601], ht.2.2.2.2.2.2.1⟩)
    (fun i hi t ht => ?_) _ h0 |>.mono (fun u hu => ?_) le_rfl
  · obtain ⟨ti, tO, td, tp, t687, t689, t691, tr, tm, tv⟩ := ht
    refine (CSi_run (tick t) l nU i LT CS (by rw [tick_ptrs, tp 601 (by decide), h601])
      (by rw [tick_ptrs, tp 605 (by decide), h605]) (by rw [tick_ptrs, tp 631 (by decide), h631])
      (by rw [tick_ptrs, t687]) (by rw [tick_ptrs, t689]) (by rw [tick_ptrs, tp 10 (by decide), h10])
      (by rw [tick_regs, tr 601 (by decide), h601r])).mono (fun u hu => ?_) le_rfl
    show Inv (i + 1) u
    obtain ⟨ui, uO, ud, up, u687, u689, u691, ur, um, uv⟩ := hu
    have hil : (i : ℤ) < l := by exact_mod_cast hi
    refine ⟨by rw [ui]; exact ti, by rw [uO]; exact tO, by rw [ud]; exact td,
      fun q hq => by rw [up q hq]; exact tp q hq, ?_, ?_, ?_, fun q h1 => by rw [ur q h1]; exact tr q h1,
      fun a ha => ?_, fun i' hi' j hj => ?_⟩
    · rw [u687]; push_cast; ring
    · rw [u689]; push_cast; ring
    · rw [u691, tick_ptrs, t691]; push_cast; ring
    · have hl0 : (0 : ℤ) ≤ i * l := by positivity
      have hl1 : (0 : ℤ) ≤ l := by positivity
      have ha1 : a < CS + i * l ∨ CS + (i + 1) * l ≤ a := by
        rcases ha with h | h
        · left; linarith
        · right; push_cast at h ⊢; linarith
      have ha2 : a < CS ∨ CS + i * l ≤ a := by
        rcases ha with h | h
        · left; exact h
        · right; push_cast at h; nlinarith
      rw [um a ha1]; exact tm a ha2
    · have hjl : (j : ℤ) < l := by exact_mod_cast hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
      · have hi'' : (i' : ℤ) + 1 ≤ i := by exact_mod_cast hi'
        have hm : ((i' : ℤ) + 1) * l ≤ i * l := mul_le_mul_of_nonneg_right hi'' (by positivity)
        rw [um _ (Or.inl (by linarith))]
        exact tv i' hi' j hj
      · rw [uv j hj, tick_intMem, ti]
  · obtain ⟨sT, ⟨ti, tO, td, tp, t687, t689, t691, tr, tm, tv⟩, rfl⟩ := hu
    refine ⟨ti, tO, td, tp, tr, fun a ha => tm a ?_, tv⟩
    rcases ha with h | h
    · exact Or.inl h
    · right; push_cast at h ⊢; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SGj_noLoop : SGj.NoLoop := by simp [SGj, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SGj_steps (y : MState) : SGj.steps y ≤ 8 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [SGj, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SGj_fin (y : MState) :
    let u := SGj.fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 666 → q ≠ 668 → q ≠ 680 → q ≠ 681 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 668 = y.core.ptrs 668 + 1 ∧ u.core.ptrs 680 = y.core.ptrs 680 + 1 ∧
    u.core.ptrs 681 = y.core.ptrs 681 + 1 ∧
    (∀ q, q ≠ 611 → q ≠ 612 → u.core.regs q = y.core.regs q) ∧
    u.core.regs 612 = (if y.intMem (y.core.ptrs 680) ≤ y.core.ptrs 10 then y.core.regs 612
      else y.core.regs 612 * y.core.mem (y.core.ptrs 681)) := by
  intro u
  have E : u = SGj.fin y := rfl
  have h10' : (10 : ℕ) ≠ 666 := by decide
  by_cases h : y.intMem (y.core.ptrs 680) ≤ y.core.ptrs 10
  · rw [if_pos h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (intro q h1 h2 h3 h4; rw [E]; simp [SGj, sq, Stmt2.fin, Function.update_apply, h, h1, h2, h3, h4]; try (intro hq; subst hq; rfl))
      | (intro q h1 h2; rw [E]; simp [SGj, sq, Stmt2.fin, Function.update_apply, h, h1, h2])
      | (rw [E]; simp [SGj, sq, Stmt2.fin, Function.update_apply, h])
  · rw [if_neg h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (intro q h1 h2 h3 h4; rw [E]; simp [SGj, sq, Stmt2.fin, Function.update_apply, h, h1, h2, h3, h4]; try (intro hq; subst hq; rfl))
      | (intro q h1 h2; rw [E]; simp [SGj, sq, Stmt2.fin, Function.update_apply, h, h1, h2])
      | (rw [E]; simp [SGj, sq, Stmt2.fin, Function.update_apply, h])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SGloop_run (x : MState) (l i : ℕ) (b0 c0 : ℤ) (bit : ℕ → ℤ) (cs : ℕ → ℝ) (hi : i < l)
    (h601 : x.core.ptrs 601 = l) (h10 : x.core.ptrs 10 = 0) (h668 : x.core.ptrs 668 = (i : ℤ) + 1)
    (h680 : x.core.ptrs 680 = b0 + ((i : ℤ) + 1)) (h681 : x.core.ptrs 681 = c0 + ((i : ℤ) + 1))
    (h612 : x.core.regs 612 = 1)
    (hbit : ∀ j : ℕ, i < j → j < l → x.intMem (b0 + j) = bit j)
    (hcs : ∀ j : ℕ, i < j → j < l → x.core.mem (c0 + j) = cs j) :
    Runs (.loop 601 668 SGj) x (fun u => u.intMem = x.intMem ∧ u.core.mem = x.core.mem ∧
      u.output = x.output ∧ u.durations = x.durations ∧
      (∀ q, q ≠ 666 → q ≠ 668 → q ≠ 680 → q ≠ 681 → u.core.ptrs q = x.core.ptrs q) ∧
      (∀ q, q ≠ 611 → q ≠ 612 → u.core.regs q = x.core.regs q) ∧ u.core.regs 612 = sgR bit cs i l)
      ((l - (i + 1)) * (8 + 2) + 1) := by
  let F : ℝ → ℕ → ℝ := fun r j => if 0 < bit j then r * cs j else r
  let Inv : ℕ → MState → Prop := fun jj y => y.intMem = x.intMem ∧ y.core.mem = x.core.mem ∧
    y.output = x.output ∧ y.durations = x.durations ∧
    (∀ q, q ≠ 666 → q ≠ 668 → q ≠ 680 → q ≠ 681 → y.core.ptrs q = x.core.ptrs q) ∧
    y.core.ptrs 668 = (i : ℤ) + 1 + jj ∧ y.core.ptrs 680 = b0 + ((i : ℤ) + 1 + jj) ∧
    y.core.ptrs 681 = c0 + ((i : ℤ) + 1 + jj) ∧
    (∀ q, q ≠ 611 → q ≠ 612 → y.core.regs q = x.core.regs q) ∧
    y.core.regs 612 = ((List.range (i + 1 + jj)).filter (fun j => i < j)).foldl F 1
  have h0 : Inv 0 x := by
    refine ⟨rfl, rfl, rfl, rfl, fun q _ _ _ _ => rfl, by rw [h668]; simp, by rw [h680]; simp,
      by rw [h681]; simp, fun q _ _ => rfl, ?_⟩
    rw [h612]
    have : (List.range (i + 1 + 0)).filter (fun j => i < j) = [] := by
      rw [List.filter_eq_nil_iff]; intro a ha; simp at ha; simp; omega
    rw [this]; rfl
  refine (Runs.loop (x := 601) (y := 668) (b := SGj) Inv (l - (i + 1)) 8 (fun jj hjj y hy => ?_)
    (fun y hy => ?_) x h0).mono (fun u hu => ?_) le_rfl
  · obtain ⟨yi, ym, yo, yd, yp, y668, y680, y681, yr, y612⟩ := hy
    refine ⟨?_, ?_⟩
    · rw [yp 601 (by decide) (by decide) (by decide) (by decide), h601, y668]; push_cast; omega
    refine Runs.of_fin SGj_noLoop ?_ (SGj_steps _)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := SGj_fin (tick y)
    have hj1 : i < i + 1 + jj := by omega
    have hj2 : i + 1 + jj < l := by omega
    refine ⟨by rw [tick_intMem, c1, tick_intMem, yi], by rw [tick_mem, c2, tick_mem, ym],
      by simp only [tick] at c3 ⊢; rw [c3, yo], by simp only [tick] at c4 ⊢; rw [c4, yd],
      fun q a b c d => by rw [tick_ptrs, c5 q a b c d, tick_ptrs, yp q a b c d],
      by rw [tick_ptrs, c6, tick_ptrs, y668]; push_cast; ring,
      by rw [tick_ptrs, c7, tick_ptrs, y680]; push_cast; ring,
      by rw [tick_ptrs, c8, tick_ptrs, y681]; push_cast; ring,
      fun q a b => by rw [tick_regs, c9 q a b, tick_regs, yr q a b], ?_⟩
    rw [tick_regs, c10]
    simp only [tick_intMem, tick_ptrs, tick_regs, tick_mem]
    simp only [y680, yp 10 (by decide) (by decide) (by decide) (by decide), h10, y681, yi, ym, y612]
    rw [show i + 1 + (jj + 1) = (i + 1 + jj) + 1 by ring, List.range_succ, List.filter_append,
      List.foldl_append]
    have e1 : x.intMem (b0 + ((i : ℤ) + 1 + jj)) = bit (i + 1 + jj) := by
      rw [← hbit _ hj1 hj2]; push_cast; ring_nf
    have e2 : x.core.mem (c0 + ((i : ℤ) + 1 + jj)) = cs (i + 1 + jj) := by
      rw [← hcs _ hj1 hj2]; push_cast; ring_nf
    rw [e1, e2]
    simp only [List.filter_cons, List.filter_nil, decide_eq_true hj1, if_true, List.foldl_cons,
      List.foldl_nil, F]
    by_cases hb : bit (i + 1 + jj) ≤ 0
    · rw [if_pos hb, if_neg (by omega)]
    · rw [if_neg hb, if_pos (by omega)]
  · obtain ⟨-, -, -, -, yp, y668, -⟩ := hy
    rw [yp 601 (by decide) (by decide) (by decide) (by decide), h601, y668]; push_cast; omega
  · obtain ⟨sT, ⟨yi, ym, yo, yd, yp, -, -, -, yr, y612⟩, rfl⟩ := hu
    refine ⟨yi, ym, yo, yd, yp, yr, ?_⟩
    rw [tick_regs, y612, sgR, show i + 1 + (l - (i + 1)) = l by omega]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma iteTG_noLoop : iteTG.NoLoop := by simp [iteTG, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma iteTG_steps (y : MState) : iteTG.steps y ≤ 3 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [iteTG, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma iteTG_fin (y : MState) :
    let u := iteTG.fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧ (∀ q, q ≠ 667 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 667 = (if y.core.ptrs 665 ≤ y.core.ptrs 10 then y.core.ptrs 667 + y.core.ptrs 694
      else y.core.ptrs 667 - y.core.ptrs 694) := by
  intro u
  have E : u = iteTG.fin y := rfl
  by_cases h : y.core.ptrs 665 ≤ y.core.ptrs 10
  · rw [if_pos h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (intro q h1; rw [E]; simp [iteTG, Stmt2.fin, Function.update_apply, h, h1])
      | (rw [E]; simp [iteTG, Stmt2.fin, Function.update_apply, h])
  · rw [if_neg h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (intro q h1; rw [E]; simp [iteTG, Stmt2.fin, Function.update_apply, h, h1])
      | (rw [E]; simp [iteTG, Stmt2.fin, Function.update_apply, h])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma lin_idx {w w' i i' l : ℕ} (hi : i < l) (hi' : i' < l) (h : w' * l + i' < w * l + i + 1) :
    w' * l + i' < w * l + i ∨ (w' = w ∧ i' = i) := by
  rcases lt_trichotomy w' w with h1 | h1 | h1
  · left
    have : (w' + 1) * l ≤ w * l := Nat.mul_le_mul_right l h1
    nlinarith
  · subst h1; omega
  · exfalso
    have : (w + 1) * l ≤ w' * l := Nat.mul_le_mul_right l h1
    nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma idx_lt {w i l N : ℕ} (hw : w < N) (hi : i < l) : w * l + i < N * l := by
  have : (w + 1) * l ≤ N * l := Nat.mul_le_mul_right l hw
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Runs.ins_gen {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c c' : ℕ}
    (h : ∀ s', s' = ains i s → Runs b s' Q c) (hc : c + 1 ≤ c') : Runs (.seq (.ins i) b) s Q c' :=
  Runs.ins_le hp (h _ rfl) hc
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma TGSGi_step (s : MState) (l : ℕ) (BT TG SG CS : ℤ) (h601 : s.core.ptrs 601 = l)
    (h10 : s.core.ptrs 10 = 0)
    (hBT : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (hTG : BT + 2 ^ l * l ≤ TG) (hSG : SG + 2 ^ l * l ≤ CS ∨ CS + l * l ≤ SG)
    (w i : ℕ) (hw : w < 2 ^ l) (hi : i < l) (y : MState) (hy : InvI6 s l BT TG SG CS w i y) :
    Runs TGSGi y (InvI6 s l BT TG SG CS w (i + 1)) (l * 10 + 22) := by
  obtain ⟨⟨yo, yd, yp, yr, yI, yTG, yM, ySG⟩, y692, y695, y693, y694, y699, y696, y697, y698⟩ := hy
  have yp601 : y.core.ptrs 601 = l := by rw [yp 601 (by decide), h601]
  have yp10 : y.core.ptrs 10 = 0 := by rw [yp 10 (by decide), h10]
  have hwl : w * l + i < 2 ^ l * l := idx_lt hw hi
  have hwlZ : (w : ℤ) * l + i < 2 ^ l * l := by exact_mod_cast hwl
  have hwl0 : (0 : ℤ) ≤ (w : ℤ) * l := by positivity
  have hbit : y.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ) := by
    rw [yI _ (Or.inl (by omega)), hBT w hw i hi]
  unfold TGSGi; simp only [sq]
  refine Runs.ins_gen (i := .integerLoad 665 696) trivial (fun x1 hx1 => ?_) (c := l * 10 + 21) (by omega)
  refine Runs.ins_gen (i := .core (.pcopy 667 692)) trivial (fun x2 hx2 => ?_) (c := l * 10 + 20) (by omega)
  refine Runs.seq_le ((Runs.fin iteTG_noLoop x2).mono (fun _ h => h) (iteTG_steps _)) (fun x3 hx3 => ?_)
    (c2 := l * 10 + 17) (by omega)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := iteTG_fin x2
  rw [← hx3] at c1 c2 c3 c4 c5 c6 c7
  refine Runs.ins_gen (i := .pointerAdd 667 667 667) trivial (fun x4 hx4 => ?_) (c := l * 10 + 16) (by omega)
  refine Runs.ins_gen (i := .integerStore 697 667) trivial (fun x5 hx5 => ?_) (c := l * 10 + 15) (by omega)
  refine Runs.ins_gen (i := .core (.const 612 1)) trivial (fun x6 hx6 => ?_) (c := l * 10 + 14) (by omega)
  refine Runs.ins_gen (i := .core (.pcopy 680 696)) trivial (fun x7 hx7 => ?_) (c := l * 10 + 13) (by omega)
  refine Runs.ins_gen (i := .core (.pinc 680)) trivial (fun x8 hx8 => ?_) (c := l * 10 + 12) (by omega)
  refine Runs.ins_gen (i := .pointerAdd 681 699 693) trivial (fun x9 hx9 => ?_) (c := l * 10 + 11) (by omega)
  refine Runs.ins_gen (i := .core (.pinc 681)) trivial (fun x10 hx10 => ?_) (c := l * 10 + 10) (by omega)
  refine Runs.ins_gen (i := .core (.pcopy 668 693)) trivial (fun x11 hx11 => ?_) (c := l * 10 + 9) (by omega)
  refine Runs.ins_gen (i := .core (.pinc 668)) trivial (fun x12 hx12 => ?_) (c := l * 10 + 8) (by omega)
  
  have x2P : ∀ q, q ≠ 665 → q ≠ 667 → x2.core.ptrs q = y.core.ptrs q := by
    intro q a b; rw [hx2, hx1]; simp [Function.update_apply, a, b]
  have x2_665 : x2.core.ptrs 665 = ((w / 2 ^ i % 2 : ℕ) : ℤ) := by
    rw [hx2, hx1]; simp [y696, hbit]
  have x2_667 : x2.core.ptrs 667 = w := by rw [hx2, hx1]; simp [y692]
  
  have hv : 2 * x3.core.ptrs 667 = tgv w i := by
    rw [c7, x2_665, x2_667, x2P 10 (by decide) (by decide), yp10, x2P 694 (by decide) (by decide), y694, tgv]
    rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ i) with hb | hb
    · rw [hb]; simp
    · rw [hb]; simp
  have x3_697 : x3.core.ptrs 697 = TG + w * l + i := by
    rw [c6 697 (by decide), x2P 697 (by decide) (by decide), y697]
  have x12I : x12.intMem = Function.update y.intMem (TG + w * l + i) (tgv w i) := by
    rw [hx12, hx11, hx10, hx9, hx8, hx7, hx6, hx5, hx4]
    simp only [ains_pinc, ains_pcopy, ains_padd, ains_const, ains_istore, Function.update_self,
      Function.update_of_ne (show (697 : ℕ) ≠ 667 by decide)]
    rw [x3_697, c1, hx2, hx1, ← hv]; simp; ring
  have x12M : x12.core.mem = y.core.mem := by
    rw [hx12, hx11, hx10, hx9, hx8, hx7, hx6, hx5, hx4]; simp [c2, hx2, hx1]
  have x12o : x12.output = y.output := by
    rw [hx12, hx11, hx10, hx9, hx8, hx7, hx6, hx5, hx4]; simp [c4, hx2, hx1]
  have x12d : x12.durations = y.durations := by
    rw [hx12, hx11, hx10, hx9, hx8, hx7, hx6, hx5, hx4]; simp [c5, hx2, hx1]
  have x12R : ∀ q, q ≠ 612 → x12.core.regs q = y.core.regs q := by
    intro q hq; rw [hx12, hx11, hx10, hx9, hx8, hx7, hx6, hx5, hx4]; simp [c3, hx2, hx1, Function.update_apply, hq]
  have x12r : x12.core.regs 612 = 1 := by
    rw [hx12, hx11, hx10, hx9, hx8, hx7, hx6, hx5, hx4]; simp
  have x12P : ∀ q, q ≠ 665 → q ≠ 667 → q ≠ 668 → q ≠ 680 → q ≠ 681 → x12.core.ptrs q = y.core.ptrs q := by
    intro q a b c d e
    rw [hx12, hx11, hx10, hx9, hx8, hx7, hx6, hx5, hx4]
    simp [Function.update_apply, a, b, c, d, e]
    rw [c6 q b, x2P q a b]
  have x3P : ∀ q, q ≠ 665 → q ≠ 667 → x3.core.ptrs q = y.core.ptrs q := fun q a b => by rw [c6 q b, x2P q a b]
  have x12_668 : x12.core.ptrs 668 = (i : ℤ) + 1 := by
    rw [hx12, hx11, hx10, hx9, hx8, hx7, hx6, hx5, hx4]; simp [Function.update_apply, x3P 693 (by decide) (by decide), y693]
  have x12_680 : x12.core.ptrs 680 = (BT + w * l) + ((i : ℤ) + 1) := by
    rw [hx12, hx11, hx10, hx9, hx8, hx7, hx6, hx5, hx4]; simp [Function.update_apply, x3P 696 (by decide) (by decide), y696]
    ring
  have x12_681 : x12.core.ptrs 681 = (CS + i * l) + ((i : ℤ) + 1) := by
    rw [hx12, hx11, hx10, hx9, hx8, hx7, hx6, hx5, hx4]
    simp [Function.update_apply, x3P 693 (by decide) (by decide), x3P 699 (by decide) (by decide), y693, y699]
    ring
  have hbx : ∀ j : ℕ, i < j → j < l → x12.intMem (BT + w * l + j) = s.intMem (BT + w * l + j) := by
    intro j _ hj
    have := idx_lt hw hj
    have hZ : (w : ℤ) * l + j < 2 ^ l * l := by exact_mod_cast this
    rw [x12I, Function.update_of_ne (by omega), yI _ (Or.inl (by omega))]
  have hcx : ∀ j : ℕ, i < j → j < l → x12.core.mem (CS + i * l + j) = s.core.mem (CS + i * l + j) := by
    intro j _ hj
    have h1 := idx_lt hi hj
    have h1Z : (i : ℤ) * l + j < l * l := by exact_mod_cast h1
    have h0 : (0 : ℤ) ≤ (i : ℤ) * l := by positivity
    rw [x12M, yM _ (by rcases hSG with h | h <;> push_cast <;> omega)]
  refine Runs.seq_le (SGloop_run x12 l i (BT + w * l) (CS + i * l) (fun j => s.intMem (BT + w * l + j))
    (fun j => s.core.mem (CS + i * l + j)) hi
    (by rw [x12P 601 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact yp601)
    (by rw [x12P 10 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact yp10)
    x12_668 x12_680 x12_681 x12r hbx hcx) (fun x13 h13 => ?_) (c2 := 7) (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := h13
  refine Runs.of_fin (by simp [Stmt2.NoLoop, Plain]) ?_ ((Stmt2.steps_le_msteps _ _).trans (by simp [Stmt2.msteps]))
  generalize hu : Stmt2.fin _ x13 = u
  have uI : u.intMem = x13.intMem := by rw [← hu]; simp [Stmt2.fin]
  have uM : u.core.mem = Function.update x13.core.mem (x13.core.ptrs 698) (x13.core.regs 612) := by
    rw [← hu]; simp [Stmt2.fin]
  have uo : u.output = x13.output := by rw [← hu]; simp [Stmt2.fin]
  have ud : u.durations = x13.durations := by rw [← hu]; simp [Stmt2.fin]
  have uR : u.core.regs = x13.core.regs := by rw [← hu]; simp [Stmt2.fin]
  have uP : ∀ q, q ≠ 693 → q ≠ 694 → q ≠ 696 → q ≠ 697 → q ≠ 698 → q ≠ 699 →
      u.core.ptrs q = x13.core.ptrs q := by
    intro q a b c d e f; rw [← hu]; simp [Stmt2.fin, Function.update_apply, a, b, c, d, e, f]
  have u693 : u.core.ptrs 693 = x13.core.ptrs 693 + 1 := by rw [← hu]; simp [Stmt2.fin, Function.update_apply]
  have u694 : u.core.ptrs 694 = x13.core.ptrs 694 + x13.core.ptrs 694 := by
    rw [← hu]; simp [Stmt2.fin, Function.update_apply]
  have u696 : u.core.ptrs 696 = x13.core.ptrs 696 + 1 := by rw [← hu]; simp [Stmt2.fin, Function.update_apply]
  have u697 : u.core.ptrs 697 = x13.core.ptrs 697 + 1 := by rw [← hu]; simp [Stmt2.fin, Function.update_apply]
  have u698 : u.core.ptrs 698 = x13.core.ptrs 698 + 1 := by rw [← hu]; simp [Stmt2.fin, Function.update_apply]
  have u699 : u.core.ptrs 699 = x13.core.ptrs 699 + x13.core.ptrs 601 := by
    rw [← hu]; simp [Stmt2.fin, Function.update_apply]
  have xP : ∀ q, q ≠ 665 → q ≠ 666 → q ≠ 667 → q ≠ 668 → q ≠ 680 → q ≠ 681 →
      x13.core.ptrs q = y.core.ptrs q := fun q a b c d e f => by rw [d5 q b d e f, x12P q a c d e f]
  have x698 : x13.core.ptrs 698 = SG + w * l + i := by
    rw [xP 698 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y698]
  have hp1 : ((w * l + (i + 1) : ℕ) : ℤ) = (w : ℤ) * l + i + 1 := by push_cast; ring
  refine ⟨⟨by rw [uo, d3, x12o, yo], by rw [ud, d4, x12d, yd], fun q hq => ?_, fun q a b => ?_,
    fun a ha => ?_, fun w' i' hi' hw' => ?_, fun a ha => ?_, fun w' i' hi' hw' => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hq' := hq
    simp only [TGSGp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hq'
    rw [uP q a8 a9 a11 a12 a13 a14, xP q a1 a2 a3 a4 a5 a6, yp q hq]
  · rw [uR, d6 q a b, x12R q b, yr q a b]
  · rw [hp1] at ha
    rw [uI, d1, x12I, Function.update_of_ne (by omega), yI _ (by push_cast; omega)]
  · rw [uI, d1, x12I]
    rcases lin_idx hi hi' hw' with h | ⟨rfl, rfl⟩
    · have hZ : (w' : ℤ) * l + i' < w * l + i := by exact_mod_cast h
      rw [Function.update_of_ne (by omega), yTG w' i' hi' h]
    · rw [Function.update_self]
  · rw [hp1] at ha
    rw [uM, d2, x698, Function.update_of_ne (by omega), x12M, yM _ (by push_cast; omega)]
  · rw [uM, d2, x698]
    rcases lin_idx hi hi' hw' with h | ⟨rfl, rfl⟩
    · have hZ : (w' : ℤ) * l + i' < w * l + i := by exact_mod_cast h
      rw [Function.update_of_ne (by omega), x12M, ySG w' i' hi' h]
    · rw [Function.update_self, d7]
  · rw [uP 692 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      xP 692 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y692]
  · rw [uP 695 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      xP 695 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y695]
  · rw [u693, xP 693 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y693]; push_cast; ring
  · rw [u694, xP 694 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y694]; ring
  · rw [u699, xP 699 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y699,
      xP 601 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), yp601]; push_cast; ring
  · rw [u696, xP 696 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y696]; push_cast; ring
  · rw [u697, xP 697 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y697]; push_cast; ring
  · rw [u698, x698]; push_cast; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma TGSGw_step (s : MState) (l : ℕ) (BT TG SG CS : ℤ) (h601 : s.core.ptrs 601 = l)
    (h10 : s.core.ptrs 10 = 0) (h678 : s.core.ptrs 678 = CS)
    (hBT : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (hTG : BT + 2 ^ l * l ≤ TG) (hSG : SG + 2 ^ l * l ≤ CS ∨ CS + l * l ≤ SG)
    (w : ℕ) (hw : w < 2 ^ l) (y : MState) (hy : InvW s l BT TG SG CS w y) :
    Runs TGSGw y (fun s1 => InvW s l BT TG SG CS (w + 1) (tick s1)) (4 + (l * (l * 10 + 22 + 2) + 1) + 2) := by
  obtain ⟨⟨yo, yd, yp, yr, yI, yTG, yM, ySG⟩, y692, y695, y697, y698⟩ := hy
  unfold TGSGw; simp only [sq]
  refine Runs.ins_gen (i := .core (.pset 693 0)) trivial (fun x1 hx1 => ?_) (c := 3 + (l * (l * 10 + 22 + 2) + 1) + 2) (by omega)
  refine Runs.ins_gen (i := .core (.pset 694 1)) trivial (fun x2 hx2 => ?_) (c := 2 + (l * (l * 10 + 22 + 2) + 1) + 2) (by omega)
  refine Runs.ins_gen (i := .core (.pcopy 699 678)) trivial (fun x3 hx3 => ?_) (c := 1 + (l * (l * 10 + 22 + 2) + 1) + 2) (by omega)
  refine Runs.ins_gen (i := .core (.pcopy 696 695)) trivial (fun x4 hx4 => ?_) (c := (l * (l * 10 + 22 + 2) + 1) + 2) (by omega)
  have h0 : InvI6 s l BT TG SG CS w 0 x4 := by
    subst hx1 hx2 hx3 hx4
    refine ⟨⟨by simp [yo], by simp [yd], fun q hq => ?_, fun q a b => by simp [yr q a b],
      fun a ha => by simp at ha ⊢; exact yI a (by simpa using ha), fun w' i' hi' hw' => ?_,
      fun a ha => by simp at ha ⊢; exact yM a (by simpa using ha), fun w' i' hi' hw' => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hq' := hq
      simp only [TGSGp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hq'
      simp [Function.update_apply, a8, a9, a11, a14, yp q hq]
    · simp only [add_zero] at hw'; simp [yTG w' i' hi' hw']
    · simp only [add_zero] at hw'; simp [ySG w' i' hi' hw']
    · simp [Function.update_apply, y692]
    · simp [Function.update_apply, y695]
    · simp
    · simp
    · simp [Function.update_apply, yp 678 (by decide), h678]
    · simp [Function.update_apply, y695]
    · simp [Function.update_apply, y697]
    · simp [Function.update_apply, y698]
  refine Runs.seq_le (Runs.forLoop (x := 601) (y := 693) (b := TGSGi) (InvI6 s l BT TG SG CS w) l (l * 10 + 22)
    (fun j st hs => ⟨by rw [hs.1.2.2.1 601 (by decide), h601], hs.2.2.2.1⟩)
    (fun j hj st hs => (TGSGi_step s l BT TG SG CS h601 h10 hBT hTG hSG w j hw hj (tick st) hs).mono
      (fun s1 h => h) le_rfl) x4 h0) (fun u hu => ?_) (c2 := 2) le_rfl
  obtain ⟨sT, hT, rfl⟩ := hu
  obtain ⟨⟨tO, td, tp, tr, tI, tTG, tM, tSG⟩, t692, t695, t693, t694, t699, t696, t697, t698⟩ := hT
  refine Runs.ins_gen (i := .pointerAdd 695 695 601) trivial (fun x5 hx5 => ?_) (c := 1) le_rfl
  refine Runs.ins (i := .core (.pinc 692)) trivial ?_
  subst hx5
  have e : (w + 1) * l = w * l + l := by ring
  have tp601 : sT.core.ptrs 601 = l := by rw [tp 601 (by decide), h601]
  refine ⟨⟨by simp [tO], by simp [td], fun q hq => ?_, fun q a b => by simp [tr q a b],
    fun a ha => ?_, fun w' i' hi' hw' => ?_, fun a ha => ?_, fun w' i' hi' hw' => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hq' := hq
    simp only [TGSGp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hq'
    simp [Function.update_apply, a7, a10, tp q hq]
  · rw [e] at ha; simp; exact tI a ha
  · rw [e] at hw'; simp; exact tTG w' i' hi' hw'
  · rw [e] at ha; simp; exact tM a ha
  · rw [e] at hw'; simp; exact tSG w' i' hi' hw'
  · simp [Function.update_apply, t692]
  · simp [Function.update_apply, t695, tp601]; ring
  · simp [Function.update_apply, t697]; ring
  · simp [Function.update_apply, t698]; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem TGSG_run (s : MState) (l : ℕ) (BT TG SG CS : ℤ) (h601 : s.core.ptrs 601 = l)
    (h650 : s.core.ptrs 650 = 2 ^ l) (h633 : s.core.ptrs 633 = BT) (h634 : s.core.ptrs 634 = TG)
    (h673 : s.core.ptrs 673 = SG) (h678 : s.core.ptrs 678 = CS) (h10 : s.core.ptrs 10 = 0)
    (hBT : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (hTG : BT + 2 ^ l * l ≤ TG) (hSG : SG + 2 ^ l * l ≤ CS ∨ CS + l * l ≤ SG) :
    Runs TGSG s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ TGSGp → u.core.ptrs q = s.core.ptrs q) ∧
      (∀ q, q ≠ 611 → q ≠ 612 → u.core.regs q = s.core.regs q) ∧
      (∀ a, (a < TG ∨ TG + 2 ^ l * l ≤ a) → u.intMem a = s.intMem a) ∧
      (∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → u.intMem (TG + w * l + i) =
        2 * (if w / 2 ^ i % 2 = 1 then (w : ℤ) - 2 ^ i else (w : ℤ) + 2 ^ i)) ∧
      (∀ a, (a < SG ∨ SG + 2 ^ l * l ≤ a) → u.core.mem a = s.core.mem a) ∧
      (∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → u.core.mem (SG + w * l + i) =
        sgR (fun j => s.intMem (BT + w * l + j)) (fun j => s.core.mem (CS + i * l + j)) i l))
      (2 ^ l * (l * (l * 10 + 30) + 10) + 6) := by
  have hcost : 4 + (2 ^ l * ((4 + (l * (l * 10 + 22 + 2) + 1) + 2) + 2) + 1) ≤
      2 ^ l * (l * (l * 10 + 30) + 10) + 6 := by
    have : (4 + (l * (l * 10 + 22 + 2) + 1) + 2) + 2 ≤ l * (l * 10 + 30) + 10 := by nlinarith
    have := Nat.mul_le_mul_left (2 ^ l) this
    omega
  refine Runs.mono ?_ (fun u hu => hu) hcost
  unfold TGSG; simp only [sq]
  refine Runs.ins_gen (i := .core (.pset 692 0)) trivial (fun x1 hx1 => ?_) (c := 3 + (2 ^ l * ((4 + (l * (l * 10 + 22 + 2) + 1) + 2) + 2) + 1)) (by omega)
  refine Runs.ins_gen (i := .core (.pcopy 695 633)) trivial (fun x2 hx2 => ?_) (c := 2 + (2 ^ l * ((4 + (l * (l * 10 + 22 + 2) + 1) + 2) + 2) + 1)) (by omega)
  refine Runs.ins_gen (i := .core (.pcopy 697 634)) trivial (fun x3 hx3 => ?_) (c := 1 + (2 ^ l * ((4 + (l * (l * 10 + 22 + 2) + 1) + 2) + 2) + 1)) (by omega)
  refine Runs.ins_gen (i := .core (.pcopy 698 673)) trivial (fun x4 hx4 => ?_) (c := 2 ^ l * ((4 + (l * (l * 10 + 22 + 2) + 1) + 2) + 2) + 1) (by omega)
  have h0 : InvW s l BT TG SG CS 0 x4 := by
    subst hx1 hx2 hx3 hx4
    refine ⟨⟨by simp, by simp, fun q hq => ?_, fun q a b => by simp,
      fun a ha => by simp, fun w' i' hi' hw' => by simp at hw',
      fun a ha => by simp, fun w' i' hi' hw' => by simp at hw'⟩, ?_, ?_, ?_, ?_⟩
    · have hq' := hq
      simp only [TGSGp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hq'
      simp [Function.update_apply, a7, a10, a12, a13]
    · simp [Function.update_apply]
    · simp [Function.update_apply, h633]
    · simp [Function.update_apply, h634]
    · simp [Function.update_apply, h673]
  refine (Runs.forLoop (x := 650) (y := 692) (b := TGSGw) (InvW s l BT TG SG CS) (2 ^ l)
    ((4 + (l * (l * 10 + 22 + 2) + 1) + 2))
    (fun j st hs => ⟨by rw [hs.1.2.2.1 650 (by decide), h650]; push_cast; rfl, hs.2.1⟩)
    (fun j hj st hs => TGSGw_step s l BT TG SG CS h601 h10 h678 hBT hTG hSG j hj (tick st) hs) x4 h0).mono
    (fun u hu => ?_) le_rfl
  obtain ⟨sT, ⟨⟨tO, td, tp, tr, tI, tTG, tM, tSG⟩, -⟩, rfl⟩ := hu
  have hN : ((2 ^ l * l : ℕ) : ℤ) = 2 ^ l * l := by push_cast; ring
  refine ⟨tO, td, tp, tr, fun a ha => tI a (by rw [hN]; exact ha), fun w hw i hi => ?_,
    fun a ha => tM a (by rw [hN]; exact ha), fun w hw i hi => ?_⟩
  · exact tTG w i hi (idx_lt hw hi)
  · exact tSG w i hi (idx_lt hw hi)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RU_noLoop : RU.NoLoop := by simp [RU, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RU_steps (y : MState) : RU.steps y ≤ 19 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [RU, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma log_two_add (t v : ℕ) (hv : v < 2 ^ t) : Nat.log 2 (2 ^ t + v) = t := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Rv_zero' (lm : ℤ → ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (u : ℕ) : Rv lm lt 0 u = 0 := by
  rw [Rv]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Rv_step (lm : ℤ → ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (t v : ℕ) (hv : v < 2 ^ t) (u : ℕ) :
    Rv lm lt (2 ^ t + v) u = lm (Rv lm lt v u) (lt t u) := by
  rw [Rv, dif_neg (by positivity), log_two_add t v hv]
  congr 2; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Ev_zero' (lm ph : ℤ → ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (nU : ℕ) : Ev lm ph lt nU 0 = 0 := by
  rw [Ev]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Ev_step (lm ph : ℤ → ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (nU t v : ℕ) (hv : v < 2 ^ t) :
    Ev lm ph lt nU (2 ^ t + v) =
      (Ev lm ph lt nU v + ∑ u ∈ Finset.range nU, ph (Rv lm lt v u) (lt t u)) % 4 := by
  rw [Ev, dif_neg (by positivity), log_two_add t v hv]
  have : 2 ^ t + v - 2 ^ t = v := by omega
  rw [this]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Ev_rng (lm ph : ℤ → ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (nU v : ℕ) :
    0 ≤ Ev lm ph lt nU v ∧ Ev lm ph lt nU v < 4 := by
  rw [Ev]; split_ifs
  · simp
  · exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma tab_rng {im : ℤ → ℤ} (hTab : LindbladStructLearn.Mach.A1.Tab im) (a b : ℤ) (ha0 : 0 ≤ a) (ha : a ≤ 3)
    (hb0 : 0 ≤ b) (hb : b ≤ 3) :
    0 ≤ im (4 + 4 * a + b) ∧ im (4 + 4 * a + b) ≤ 3 ∧ 0 ≤ im (20 + 4 * a + b) ∧ im (20 + 4 * a + b) ≤ 3 := by
  have h := hTab ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩
  have ea : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
  have eb : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
  simp only [ea, eb] at h
  rw [h.1, h.2]
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · have := (LindbladStructLearn.letterMul ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩).isLt; omega
  · have : LindbladStructLearn.Mach.A1.phexp ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩ ≤ 3 := by
      unfold LindbladStructLearn.Mach.A1.phexp; split_ifs <;> norm_num
    omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Rv_rng {im : ℤ → ℤ} (hTab : LindbladStructLearn.Mach.A1.Tab im) (lt : ℕ → ℕ → ℤ) (l nU : ℕ)
    (hlt : ∀ t < l, ∀ x < nU, 0 ≤ lt t x ∧ lt t x ≤ 3) :
    ∀ v : ℕ, v < 2 ^ l → ∀ x < nU, 0 ≤ Rv (fun a b => im (4 + 4 * a + b)) lt v x ∧
      Rv (fun a b => im (4 + 4 * a + b)) lt v x ≤ 3 := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv x hx
    by_cases h0 : v = 0
    · subst h0; rw [Rv_zero']; norm_num
    · have hp : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 h0
      have hq : v < 2 ^ (Nat.log 2 v + 1) := Nat.lt_pow_succ_log_self (by norm_num) v
      have ht : Nat.log 2 v < l := by
        by_contra hc
        have : 2 ^ l ≤ 2 ^ Nat.log 2 v := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have e : v = 2 ^ Nat.log 2 v + (v - 2 ^ Nat.log 2 v) := by omega
      have hv' : v - 2 ^ Nat.log 2 v < 2 ^ Nat.log 2 v := by rw [pow_succ] at hq; omega
      rw [e, Rv_step _ _ _ _ hv']
      have h1 := ih (v - 2 ^ Nat.log 2 v) (by have := Nat.one_le_two_pow (n := Nat.log 2 v); omega)
        (by omega) x hx
      have h2 := hlt _ ht x hx
      have := tab_rng hTab _ _ h1.1 h1.2 h2.1 h2.2
      exact ⟨this.1, this.2.1⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RU_fin (y : MState) (X Y : ℤ) (hX : y.intMem (y.core.ptrs 651) = X) (hY : y.intMem (y.core.ptrs 653) = Y)
    (h47 : y.core.ptrs 47 = 4) (hne : 20 + 4 * X + Y ≠ y.core.ptrs 652) :
    let u := RU.fin y
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
    u.intMem = Function.update y.intMem (y.core.ptrs 652) (y.intMem (4 + 4 * X + Y)) ∧
    (∀ q, q ∉ RUp → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 651 = y.core.ptrs 651 + 1 ∧ u.core.ptrs 652 = y.core.ptrs 652 + 1 ∧
    u.core.ptrs 653 = y.core.ptrs 653 + 1 ∧ u.core.ptrs 620 = y.core.ptrs 620 + 1 ∧
    u.core.ptrs 664 = (if 4 ≤ y.core.ptrs 664 + y.intMem (20 + 4 * X + Y)
      then y.core.ptrs 664 + y.intMem (20 + 4 * X + Y) - 4 else y.core.ptrs 664 + y.intMem (20 + 4 * X + Y)) := by
  intro u
  have E : u = RU.fin y := rfl
  simp only [RU, sq, Stmt2.fin, ild, pad, ist, ps, psb, pin, skp, pcp] at E
  have e1 : X + X + (X + X) + Y = 4 * X + Y := by ring
  have e2 : 4 * X + Y + 4 = 4 + 4 * X + Y := by ring
  have e3 : 20 + (4 * X + Y) = 20 + 4 * X + Y := by ring
  have hne' : ¬ (20 + 4 * X + Y = y.core.ptrs 652) := hne
  by_cases hc : 4 ≤ y.core.ptrs 664 + y.intMem (20 + 4 * X + Y)
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 5
    · simp only [RUp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hq
      rw [E]; simp [Function.update_apply, h47, hX, hY, e1, e2, e3, hne', hc, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
    all_goals rw [E]; simp [Function.update_apply, h47, hX, hY, e1, e2, e3, hne', hc]
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 5
    · simp only [RUp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hq
      rw [E]; simp [Function.update_apply, h47, hX, hY, e1, e2, e3, hne', hc, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
      intro h; subst h; rfl
    all_goals rw [E]; simp [Function.update_apply, h47, hX, hY, e1, e2, e3, hne', hc]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma mul_succ_le {a b c : ℕ} (h : a < b) : (a : ℤ) * c + c ≤ (b : ℤ) * c := by
  have : (a + 1) * c ≤ b * c := Nat.mul_le_mul_right c h
  have := (Int.ofNat_le.2 this); push_cast at this; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RU_iter (s : MState) (l nU : ℕ) (LT R E : ℤ) (h47 : s.core.ptrs 47 = 4)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem)
    (hLT : ∀ t < l, ∀ x < nU, 0 ≤ s.intMem (LT + t * nU + x) ∧ s.intMem (LT + t * nU + x) ≤ 3)
    (hR : 36 ≤ R) (hLTR : LT + l * nU ≤ R) (hE : E = R + 2 ^ l * nU)
    (t v' V : ℕ) (hV : V = 2 ^ t + v') (hv' : v' < 2 ^ t) (hVl : V < 2 ^ l) (ht : t < l)
    (x : ℕ) (hx : x < nU) (st : MState) (hG : GI s l nU LT R E V x st)
    (q47 : st.core.ptrs 47 = 4) (q651 : st.core.ptrs 651 = R + v' * nU + x)
    (q652 : st.core.ptrs 652 = R + V * nU + x) (q653 : st.core.ptrs 653 = LT + t * nU + x)
    (q664 : st.core.ptrs 664 = (Ev (fun a b => s.intMem (4 + 4 * a + b)) (fun a b => s.intMem (20 + 4 * a + b))
      (fun t x => s.intMem (LT + t * nU + x)) nU v' + ∑ u ∈ Finset.range x,
        s.intMem (20 + 4 * Rv (fun a b => s.intMem (4 + 4 * a + b)) (fun t x => s.intMem (LT + t * nU + x)) v' u
          + s.intMem (LT + t * nU + u))) % 4) :
    let u := RU.fin st
    GI s l nU LT R E V (x + 1) u ∧ (∀ q, q ∉ RUp → u.core.ptrs q = st.core.ptrs q) ∧
    u.core.ptrs 651 = R + v' * nU + (x + 1) ∧ u.core.ptrs 652 = R + V * nU + (x + 1) ∧
    u.core.ptrs 653 = LT + t * nU + (x + 1) ∧ u.core.ptrs 620 = st.core.ptrs 620 + 1 ∧
    u.core.ptrs 664 = (Ev (fun a b => s.intMem (4 + 4 * a + b)) (fun a b => s.intMem (20 + 4 * a + b))
      (fun t x => s.intMem (LT + t * nU + x)) nU v' + ∑ u ∈ Finset.range (x + 1),
        s.intMem (20 + 4 * Rv (fun a b => s.intMem (4 + 4 * a + b)) (fun t x => s.intMem (LT + t * nU + x)) v' u
          + s.intMem (LT + t * nU + u))) % 4 := by
  intro u
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hG
  have hv'V : v' < V := by omega
  have hRng := Rv_rng hTab (fun t x => s.intMem (LT + t * nU + x)) l nU hLT v' (by omega) x hx
  set Xv := Rv (fun a b => s.intMem (4 + 4 * a + b)) (fun t x => s.intMem (LT + t * nU + x)) v' x with hXv
  have hY := hLT t ht x hx
  have m1 := mul_succ_le (c := nU) hv'V
  have m2 := mul_succ_le (c := nU) hVl
  push_cast at m2
  have hpos : (0 : ℤ) < 2 ^ l := by positivity
  have m3 := mul_succ_le (c := nU) ht
  have hx' : (x : ℤ) < nU := by exact_mod_cast hx
  have hX : st.intMem (st.core.ptrs 651) = Xv := by rw [q651]; exact g6 v' hv'V x hx
  have hYe : st.intMem (st.core.ptrs 653) = s.intMem (LT + t * nU + x) := by
    rw [q653]; exact g5 _ (Or.inl (by omega))
  have hne : 20 + 4 * Xv + s.intMem (LT + t * nU + x) ≠ st.core.ptrs 652 := by
    rw [q652]; have : (0 : ℤ) ≤ V * nU := by positivity
    omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := RU_fin st _ _ hX hYe q47 hne
  have r4 : st.intMem (4 + 4 * Xv + s.intMem (LT + t * nU + x)) = s.intMem (4 + 4 * Xv + s.intMem (LT + t * nU + x)) :=
    g5 _ (Or.inl (by omega))
  have r20 : st.intMem (20 + 4 * Xv + s.intMem (LT + t * nU + x)) = s.intMem (20 + 4 * Xv + s.intMem (LT + t * nU + x)) :=
    g5 _ (Or.inl (by omega))
  have hT := tab_rng hTab _ _ hRng.1 hRng.2 hY.1 hY.2
  refine ⟨⟨by rw [c1, g1], by rw [c2, g2], by rw [c3, g3], by rw [c4, g4], fun a ha => ?_, fun v hv y hy => ?_,
    fun v hv => ?_, fun y hy => ?_⟩, c6, by rw [c7, q651]; push_cast; ring, by rw [c8, q652]; push_cast; ring,
    by rw [c9, q653]; push_cast; ring, c10, ?_⟩
  · have h0 : (0 : ℤ) ≤ V * nU := by positivity
    have hne2 : a ≠ st.core.ptrs 652 := by rw [q652]; rcases ha with ha | ha <;> omega
    rw [c5, Function.update_apply, if_neg hne2, g5 a ha]
  · have m4 := mul_succ_le (c := nU) hv
    have hy' : (y : ℤ) < nU := by exact_mod_cast hy
    have hne2 : R + v * nU + y ≠ st.core.ptrs 652 := by rw [q652]; omega
    rw [c5, Function.update_apply, if_neg hne2, g6 v hv y hy]
  · have hvl : v < 2 ^ l := by omega
    have m5 := mul_succ_le (c := nU) hvl
    have h0 : (0 : ℤ) ≤ v := by positivity
    have hne2 : E + v ≠ st.core.ptrs 652 := by rw [q652, hE]; omega
    rw [c5, Function.update_apply, if_neg hne2, g7 v hv]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hy | rfl
    · have hyx : (y : ℤ) < x := by exact_mod_cast hy
      have hne2 : R + V * nU + y ≠ st.core.ptrs 652 := by rw [q652]; omega
      rw [c5, Function.update_apply, if_neg hne2, g8 y hy]
    · rw [c5, Function.update_apply, if_pos q652.symm, r4, hV, Rv_step _ _ _ _ hv']
  · rw [c11, r20, q664, Finset.sum_range_succ, ← hXv]
    have := Ev_rng (fun a b => s.intMem (4 + 4 * a + b)) (fun a b => s.intMem (20 + 4 * a + b))
      (fun t x => s.intMem (LT + t * nU + x)) nU v'
    split_ifs <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RV_run (s : MState) (l nU : ℕ) (LT R E : ℤ) (h47 : s.core.ptrs 47 = 4)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem)
    (hLT : ∀ t < l, ∀ x < nU, 0 ≤ s.intMem (LT + t * nU + x) ∧ s.intMem (LT + t * nU + x) ≤ 3)
    (hR : 36 ≤ R) (hLTR : LT + l * nU ≤ R) (hE : E = R + 2 ^ l * nU)
    (t v' V : ℕ) (hV : V = 2 ^ t + v') (hv' : v' < 2 ^ t) (hVl : V < 2 ^ l) (ht : t < l)
    (st : MState) (hG : GI s l nU LT R E V 0 st)
    (q47 : st.core.ptrs 47 = 4) (q605 : st.core.ptrs 605 = nU) (q651 : st.core.ptrs 651 = R + v' * nU)
    (q652 : st.core.ptrs 652 = R + V * nU) (q654 : st.core.ptrs 654 = E + v') (q655 : st.core.ptrs 655 = E + V)
    (q666 : st.core.ptrs 666 = v') (q669 : st.core.ptrs 669 = LT + t * nU) :
    Runs RV st (fun u => GI s l nU LT R E (V + 1) 0 u ∧ (∀ q, q ∉ RVp → u.core.ptrs q = st.core.ptrs q) ∧
      u.core.ptrs 651 = R + (v' + 1) * nU ∧ u.core.ptrs 652 = R + (V + 1) * nU ∧
      u.core.ptrs 654 = E + (v' + 1) ∧ u.core.ptrs 655 = E + (V + 1) ∧ u.core.ptrs 666 = v' + 1)
      (nU * 21 + 8) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hG
  have hv'V : v' < V := by omega
  unfold RV; simp only [sq]
  refine Runs.ins_le (i := .core (.pcopy 653 669)) trivial ?_ (c := 2 + (nU * (19 + 2) + 1) + 4) (by omega)
  refine Runs.ins_le (i := .integerLoad 664 654) trivial ?_ (c := 1 + (nU * (19 + 2) + 1) + 4) (by omega)
  refine Runs.ins_le (i := .core (.pset 620 0)) trivial ?_ (c := (nU * (19 + 2) + 1) + 4) (by omega)
  set y3 := ains (.core (.pset 620 0)) (ains (.integerLoad 664 654) (ains (.core (.pcopy 653 669)) st)) with hy3
  have y3p : ∀ q, q ≠ 620 → q ≠ 653 → q ≠ 664 → y3.core.ptrs q = st.core.ptrs q := by
    intro q a b c; simp [hy3, Function.update_apply, a, b, c]
  have y3i : y3.intMem = st.intMem := by simp [hy3]
  let InvU : ℕ → MState → Prop := fun x u => GI s l nU LT R E V x u ∧
    (∀ q, q ∉ RUp → u.core.ptrs q = y3.core.ptrs q) ∧
    u.core.ptrs 651 = R + v' * nU + x ∧ u.core.ptrs 652 = R + V * nU + x ∧
    u.core.ptrs 653 = LT + t * nU + x ∧ u.core.ptrs 620 = x ∧
    u.core.ptrs 664 = (Ev (fun a b => s.intMem (4 + 4 * a + b)) (fun a b => s.intMem (20 + 4 * a + b))
      (fun t x => s.intMem (LT + t * nU + x)) nU v' + ∑ u ∈ Finset.range x,
        s.intMem (20 + 4 * Rv (fun a b => s.intMem (4 + 4 * a + b)) (fun t x => s.intMem (LT + t * nU + x)) v' u
          + s.intMem (LT + t * nU + u))) % 4
  have h0 : InvU 0 y3 := by
    have hEv := Ev_rng (fun a b => s.intMem (4 + 4 * a + b)) (fun a b => s.intMem (20 + 4 * a + b))
      (fun t x => s.intMem (LT + t * nU + x)) nU v'
    refine ⟨⟨by simp [hy3, g1], by simp [hy3, g2], by simp [hy3, g3], by simp [hy3, g4], fun a ha => by rw [y3i, g5 a ha],
      fun v hv x hx => by rw [y3i, g6 v hv x hx], fun v hv => by rw [y3i, g7 v hv], fun x hx => absurd hx (by omega)⟩,
      fun q _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [y3p 651 (by decide) (by decide) (by decide), q651]; simp
    · rw [y3p 652 (by decide) (by decide) (by decide), q652]; simp
    · simp [hy3, q669]
    · simp [hy3]
    · simp only [hy3, ains_pset, ains_iload, ains_pcopy, Function.update_apply]
      simp only [show (664 : ℕ) ≠ 620 by decide, show (664 : ℕ) ≠ 653 by decide, show (654 : ℕ) ≠ 653 by decide,
        if_true, if_false, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [q654, g7 v' hv'V]
      omega
  refine Runs.seq_le (Runs.forLoop (x := 605) (y := 620) (b := RU) InvU nU 19
    (fun x u hu => ⟨by rw [hu.2.1 605 (by decide), y3p 605 (by decide) (by decide) (by decide), q605],
      hu.2.2.2.2.2.1⟩)
    (fun x hx u hu => ?_) y3 h0) (fun u hu => ?_) (c2 := 4) le_rfl
  · obtain ⟨hG, hp, p651, p652, p653, p620, p664⟩ := hu
    have p47 : (tick u).core.ptrs 47 = 4 := by
      rw [tick_ptrs, hp 47 (by decide), y3p 47 (by decide) (by decide) (by decide), q47]
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := RU_iter s l nU LT R E h47 hTab hLT hR hLTR hE t v' V hV hv' hVl ht
      x hx (tick u) hG p47 p651 p652 p653 p664
    refine Runs.of_fin RU_noLoop ?_ (RU_steps _)
    refine ⟨d1, fun q hq => ?_, by rw [tick_ptrs, d3]; push_cast; ring, by rw [tick_ptrs, d4]; push_cast; ring,
      by rw [tick_ptrs, d5]; push_cast; ring, by rw [tick_ptrs, d6, tick_ptrs, p620]; push_cast; ring, d7⟩
    rw [tick_ptrs, d2 q hq, tick_ptrs, hp q hq]
  · obtain ⟨sT, ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8⟩, hp, p651, p652, p653, p620, p664⟩, rfl⟩ := hu
    have sp : ∀ q, q ∉ RVp → sT.core.ptrs q = st.core.ptrs q := by
      intro q hq
      simp only [RVp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      have hq' : q ∉ RUp := by simp only [RUp, Finset.mem_insert, Finset.mem_singleton, not_or]; omega
      rw [hp q hq', y3p q (by omega) (by omega) (by omega)]
    have s654 : sT.core.ptrs 654 = E + v' := by rw [hp 654 (by decide), y3p 654 (by decide) (by decide) (by decide), q654]
    have s655 : sT.core.ptrs 655 = E + V := by rw [hp 655 (by decide), y3p 655 (by decide) (by decide) (by decide), q655]
    have s666 : sT.core.ptrs 666 = v' := by rw [hp 666 (by decide), y3p 666 (by decide) (by decide) (by decide), q666]
    have hEV : sT.core.ptrs 664 = Ev (fun a b => s.intMem (4 + 4 * a + b)) (fun a b => s.intMem (20 + 4 * a + b))
        (fun t x => s.intMem (LT + t * nU + x)) nU V := by
      rw [p664, hV, Ev_step _ _ _ _ _ _ hv']
    refine Runs.ins_le (i := .integerStore 655 664) trivial ?_ (c := 3) (by omega)
    refine Runs.ins_le (i := .core (.pinc 654)) trivial ?_ (c := 2) (by omega)
    refine Runs.ins_le (i := .core (.pinc 655)) trivial ?_ (c := 1) (by omega)
    refine Runs.ins (i := .core (.pinc 666)) trivial ?_
    simp only [ains_istore, ains_pinc, tick_eq]
    have hpos : (0 : ℤ) < 2 ^ l := by positivity
    have m2 := mul_succ_le (c := nU) hVl
    push_cast at m2
    have hV0 : (0 : ℤ) ≤ V * nU := by positivity
    refine ⟨⟨g1, g2, g3, g4, fun a ha => ?_, fun v hv x hx => ?_, fun v hv => ?_, fun x hx => absurd hx (by omega)⟩,
      fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hne : a ≠ E + V := by
        have : (V : ℤ) < 2 ^ l := by exact_mod_cast hVl
        rcases ha with ha | ha <;> omega
      simp only [Function.update_apply, s655, if_neg hne]; exact g5 a ha
    · have hvl : v < 2 ^ l := by omega
      have m5 := mul_succ_le (c := nU) hvl
      push_cast at m5
      have hx' : (x : ℤ) < nU := by exact_mod_cast hx
      have hne : R + v * nU + x ≠ E + V := by
        have : (0 : ℤ) ≤ V := by positivity
        omega
      simp only [Function.update_apply, s655, if_neg hne]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · exact g6 v hv x hx
      · exact g8 x hx
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · have hne : E + v ≠ E + V := by
          have : (v : ℤ) < V := by exact_mod_cast hv
          omega
        simp only [Function.update_apply, s655, if_neg hne]; exact g7 v hv
      · simp only [Function.update_apply, s655, if_true, hEV]
    · have h1 : q ≠ 666 := by rintro rfl; exact hq (by decide)
      have h2 : q ≠ 655 := by rintro rfl; exact hq (by decide)
      have h3 : q ≠ 654 := by rintro rfl; exact hq (by decide)
      simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3]; exact sp q hq
    · simp only [Function.update_apply]; simp; rw [p651]; push_cast; ring
    · simp only [Function.update_apply]; simp; rw [p652]; push_cast; ring
    · simp [Function.update_apply, s654]; ring
    · simp [Function.update_apply, s655]; ring
    · simp [Function.update_apply, s666]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RT_run (s : MState) (l nU : ℕ) (LT R E : ℤ) (h47 : s.core.ptrs 47 = 4)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem)
    (hLT : ∀ t < l, ∀ x < nU, 0 ≤ s.intMem (LT + t * nU + x) ∧ s.intMem (LT + t * nU + x) ≤ 3)
    (hR : 36 ≤ R) (hLTR : LT + l * nU ≤ R) (hE : E = R + 2 ^ l * nU)
    (t : ℕ) (ht : t < l) (st : MState) (hG : GI s l nU LT R E (2 ^ t) 0 st)
    (q47 : st.core.ptrs 47 = 4) (q605 : st.core.ptrs 605 = nU) (q635 : st.core.ptrs 635 = R)
    (q636 : st.core.ptrs 636 = E) (q652 : st.core.ptrs 652 = R + (2 ^ t : ℕ) * nU)
    (q655 : st.core.ptrs 655 = E + (2 ^ t : ℕ)) (q669 : st.core.ptrs 669 = LT + t * nU)
    (q694 : st.core.ptrs 694 = (2 ^ t : ℕ)) (q667 : st.core.ptrs 667 = t) :
    Runs RT st (fun u => GI s l nU LT R E (2 ^ (t + 1)) 0 u ∧ (∀ q, q ∉ RTp → u.core.ptrs q = st.core.ptrs q) ∧
      u.core.ptrs 652 = R + (2 ^ (t + 1) : ℕ) * nU ∧ u.core.ptrs 655 = E + (2 ^ (t + 1) : ℕ) ∧
      u.core.ptrs 669 = LT + (t + 1 : ℕ) * nU ∧ u.core.ptrs 694 = (2 ^ (t + 1) : ℕ) ∧ u.core.ptrs 667 = (t + 1 : ℕ))
      (2 ^ t * (nU * 21 + 10) + 7) := by
  have e2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
  have hTl : 2 ^ (t + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) ht
  unfold RT; simp only [sq]
  refine Runs.ins_le (i := .core (.pcopy 651 635)) trivial ?_ (c := 2 + (2 ^ t * (nU * 21 + 8 + 2) + 1) + 3) (by ring_nf; omega)
  refine Runs.ins_le (i := .core (.pcopy 654 636)) trivial ?_ (c := 1 + (2 ^ t * (nU * 21 + 8 + 2) + 1) + 3) (by omega)
  refine Runs.ins_le (i := .core (.pset 666 0)) trivial ?_ (c := (2 ^ t * (nU * 21 + 8 + 2) + 1) + 3) (by omega)
  set y3 := ains (.core (.pset 666 0)) (ains (.core (.pcopy 654 636)) (ains (.core (.pcopy 651 635)) st)) with hy3
  have y3p : ∀ q, q ≠ 651 → q ≠ 654 → q ≠ 666 → y3.core.ptrs q = st.core.ptrs q := by
    intro q a b c; simp [hy3, Function.update_apply, a, b, c]
  let InvV : ℕ → MState → Prop := fun v' u => GI s l nU LT R E (2 ^ t + v') 0 u ∧
    (∀ q, q ∉ RVp → u.core.ptrs q = y3.core.ptrs q) ∧
    u.core.ptrs 651 = R + v' * nU ∧ u.core.ptrs 652 = R + (2 ^ t + v' : ℕ) * nU ∧
    u.core.ptrs 654 = E + v' ∧ u.core.ptrs 655 = E + (2 ^ t + v' : ℕ) ∧ u.core.ptrs 666 = v'
  have h0 : InvV 0 y3 := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hG
    refine ⟨⟨by simp [hy3, g1], by simp [hy3, g2], by simp [hy3, g3], by simp [hy3, g4], fun a ha => by simp [hy3, g5 a ha],
      fun v hv x hx => by simp [hy3, g6 v hv x hx], fun v hv => by simp [hy3, g7 v hv],
      fun x hx => absurd hx (by omega)⟩, fun q _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hy3, q635]
    · rw [y3p 652 (by decide) (by decide) (by decide), q652]; simp
    · simp [hy3, q636]
    · rw [y3p 655 (by decide) (by decide) (by decide), q655]; simp
    · simp [hy3]
  refine Runs.seq_le (Runs.forLoop (x := 694) (y := 666) (b := RV) InvV (2 ^ t) (nU * 21 + 8)
    (fun v' u hu => ⟨by rw [hu.2.1 694 (by decide), y3p 694 (by decide) (by decide) (by decide), q694],
      hu.2.2.2.2.2.2⟩)
    (fun v' hv' u hu => ?_) y3 h0) (fun u hu => ?_) (c2 := 3) le_rfl
  · obtain ⟨hG, hp, p651, p652, p654, p655, p666⟩ := hu
    have hp' : ∀ q, q ∉ RVp → (tick u).core.ptrs q = st.core.ptrs q := by
      intro q hq
      simp only [RVp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      rw [tick_ptrs, hp q (by simp only [RVp, Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
        y3p q (by omega) (by omega) (by omega)]
    refine (RV_run s l nU LT R E h47 hTab hLT hR hLTR hE t v' (2 ^ t + v') rfl hv' (by omega) ht (tick u) hG
      (by rw [hp' 47 (by decide), q47]) (by rw [hp' 605 (by decide), q605]) p651 p652 p654 p655 p666
      (by rw [hp' 669 (by decide), q669])).mono (fun w hw => ?_) le_rfl
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hw
    refine ⟨d1, fun q hq => ?_, by rw [tick_ptrs, d3]; push_cast; ring, by rw [tick_ptrs, d4]; push_cast; ring,
      by rw [tick_ptrs, d5]; push_cast; ring, by rw [tick_ptrs, d6]; push_cast; ring, by rw [tick_ptrs, d7]; push_cast; ring⟩
    rw [tick_ptrs, d2 q hq, tick_ptrs, hp q hq]
  · obtain ⟨sT, ⟨hG, hp, p651, p652, p654, p655, p666⟩, rfl⟩ := hu
    have sp : ∀ q, q ∉ RVp → sT.core.ptrs q = st.core.ptrs q := by
      intro q hq
      simp only [RVp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      rw [hp q (by simp only [RVp, Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
        y3p q (by omega) (by omega) (by omega)]
    refine Runs.ins_le (i := .pointerAdd 669 669 605) trivial ?_ (c := 2) (by omega)
    refine Runs.ins_le (i := .pointerAdd 694 694 694) trivial ?_ (c := 1) (by omega)
    refine Runs.ins (i := .core (.pinc 667)) trivial ?_
    simp only [ains_padd, ains_pinc, tick_eq]
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hG
    refine ⟨⟨g1, g2, g3, g4, g5, by rw [e2]; exact g6, by rw [e2]; exact g7, fun x hx => absurd hx (by omega)⟩,
      fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : q ≠ 667 := by rintro rfl; exact hq (by decide)
      have h2 : q ≠ 694 := by rintro rfl; exact hq (by decide)
      have h3 : q ≠ 669 := by rintro rfl; exact hq (by decide)
      simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3]
      exact sp q (by simp only [RTp, RVp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq ⊢; omega)
    · simp [Function.update_apply, p652, e2]
    · simp [Function.update_apply, p655, e2]
    · simp [Function.update_apply, sp 669 (by decide), sp 605 (by decide), q669, q605]; ring
    · simp [Function.update_apply, sp 694 (by decide), q694, e2]
    · simp [Function.update_apply, sp 667 (by decide), q667]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sum_pow_bound (c l : ℕ) : ∑ j ∈ Finset.range l, (2 ^ j * c + 7 + 2) ≤ 2 ^ l * c + 9 * l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ]
    have : 2 ^ (l + 1) * c = 2 ^ l * c + 2 ^ l * c := by ring
    omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ZRO2_noLoop : RBL.ZRO2.NoLoop := by simp [RBL.ZRO2, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ZRO2_steps (y : MState) : RBL.ZRO2.steps y ≤ 3 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [RBL.ZRO2, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem RBL_run (s : MState) (l nU : ℕ) (LT R E : ℤ) (h601 : s.core.ptrs 601 = l) (h605 : s.core.ptrs 605 = nU)
    (h631 : s.core.ptrs 631 = LT) (h635 : s.core.ptrs 635 = R) (h636 : s.core.ptrs 636 = E)
    (h10 : s.core.ptrs 10 = 0) (h47 : s.core.ptrs 47 = 4) (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem)
    (hLT : ∀ t < l, ∀ x < nU, 0 ≤ s.intMem (LT + t * nU + x) ∧ s.intMem (LT + t * nU + x) ≤ 3)
    (hR : 36 ≤ R) (hLTR : LT + l * nU ≤ R) (hE : E = R + 2 ^ l * nU) :
    Runs RBL s (fun u => u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q, q ∉ RBp → u.core.ptrs q = s.core.ptrs q) ∧
      (∀ a, (a < R ∨ E + 2 ^ l ≤ a) → u.intMem a = s.intMem a) ∧
      ∀ v : ℕ, v < 2 ^ l →
        (∀ x : ℕ, x < nU → u.intMem (R + v * nU + x) =
          Rv (fun a b => s.intMem (4 + 4 * a + b)) (fun t x => s.intMem (LT + t * nU + x)) v x) ∧
        u.intMem (E + v) = Ev (fun a b => s.intMem (4 + 4 * a + b)) (fun a b => s.intMem (20 + 4 * a + b))
          (fun t x => s.intMem (LT + t * nU + x)) nU v)
      (2 ^ l * (nU * 22 + 12) + l * 12 + nU * 5 + 20) := by
  have hpos : (0 : ℤ) < 2 ^ l := by positivity
  have hnU0 : (0 : ℤ) ≤ nU := by positivity
  have hRE : R + nU ≤ E := by
    rw [hE]; have : (1 : ℤ) ≤ 2 ^ l := by exact_mod_cast Nat.one_le_two_pow
    nlinarith
  unfold RBL; simp only [sq]
  refine Runs.ins_le (i := .core (.pcopy 652 635)) trivial ?_
    (c := 1 + (nU * (3 + 2) + 1) + (6 + (∑ j ∈ Finset.range l, (2 ^ j * (nU * 21 + 10) + 7 + 2) + 1))) (by
      have := sum_pow_bound (nU * 21 + 10) l
      have h2 : 2 ^ l * (nU * 21 + 10) ≤ 2 ^ l * (nU * 22 + 12) := Nat.mul_le_mul_left _ (by omega)
      omega)
  refine Runs.ins_le (i := .core (.pset 620 0)) trivial ?_
    (c := (nU * (3 + 2) + 1) + (6 + (∑ j ∈ Finset.range l, (2 ^ j * (nU * 21 + 10) + 7 + 2) + 1))) (by omega)
  set y2 := ains (.core (.pset 620 0)) (ains (.core (.pcopy 652 635)) s) with hy2
  let InvZ : ℕ → MState → Prop := fun x u => u.core.mem = s.core.mem ∧ u.core.regs = s.core.regs ∧
    u.output = s.output ∧ u.durations = s.durations ∧
    (∀ q, q ≠ 620 → q ≠ 652 → u.core.ptrs q = s.core.ptrs q) ∧ u.core.ptrs 652 = R + x ∧
    u.core.ptrs 620 = x ∧ (∀ a, (a < R ∨ R + x ≤ a) → u.intMem a = s.intMem a) ∧
    (∀ x' : ℕ, x' < x → u.intMem (R + x') = 0)
  have h0 : InvZ 0 y2 := by
    refine ⟨by simp [hy2], by simp [hy2], by simp [hy2], by simp [hy2], fun q a b => by simp [hy2, a, b,
      Function.update_apply], by simp [hy2, h635], by simp [hy2], fun a _ => by simp [hy2], fun x hx => absurd hx (by omega)⟩
  refine Runs.seq_le (Runs.forLoop (x := 605) (y := 620) (b := RBL.ZRO2) InvZ nU 3
    (fun x u hu => ⟨by rw [hu.2.2.2.2.1 605 (by decide) (by decide), h605], hu.2.2.2.2.2.2.1⟩)
    (fun x hx u hu => ?_) y2 h0) (fun u hu => ?_) le_rfl
  · obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := hu
    refine Runs.of_fin ZRO2_noLoop ?_ (ZRO2_steps _)
    simp only [RBL.ZRO2, sq, Stmt2.fin, ist, pin, ains_istore, ains_pinc, tick_eq]
    have p10 : u.core.ptrs 10 = 0 := by rw [z5 10 (by decide) (by decide), h10]
    have hx' : (x : ℤ) < nU := by exact_mod_cast hx
    refine ⟨z1, z2, z3, z4, fun q a b => ?_, ?_, ?_, fun a ha => ?_, fun x' hx' => ?_⟩
    · simp [Function.update_apply, a, b, z5 q a b]
    · simp [Function.update_apply, z6]; ring
    · simp [Function.update_apply, z7]
    · have : a ≠ R + x := by push_cast at ha; rcases ha with ha | ha <;> omega
      simp [Function.update_apply, z6, this, z8 a (by push_cast at ha; rcases ha with ha | ha <;> omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hx' with hx' | rfl
      · have : (x' : ℤ) < x := by exact_mod_cast hx'
        have hne : R + x' ≠ R + x := by omega
        simp [Function.update_apply, z6, hne, z9 x' hx']
      · simp [Function.update_apply, z6, p10]
  · obtain ⟨sT, ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9⟩, rfl⟩ := hu
    refine Runs.ins_le (i := .core (.pcopy 655 636)) trivial ?_ (c := 5 + (∑ j ∈ Finset.range l, (2 ^ j * (nU * 21 + 10) + 7 + 2) + 1)) (by omega)
    refine Runs.ins_le (i := .integerStore 655 10) trivial ?_ (c := 4 + (∑ j ∈ Finset.range l, (2 ^ j * (nU * 21 + 10) + 7 + 2) + 1)) (by omega)
    refine Runs.ins_le (i := .core (.pinc 655)) trivial ?_ (c := 3 + (∑ j ∈ Finset.range l, (2 ^ j * (nU * 21 + 10) + 7 + 2) + 1)) (by omega)
    refine Runs.ins_le (i := .core (.pcopy 669 631)) trivial ?_ (c := 2 + (∑ j ∈ Finset.range l, (2 ^ j * (nU * 21 + 10) + 7 + 2) + 1)) (by omega)
    refine Runs.ins_le (i := .core (.pset 694 1)) trivial ?_ (c := 1 + (∑ j ∈ Finset.range l, (2 ^ j * (nU * 21 + 10) + 7 + 2) + 1)) (by omega)
    refine Runs.ins_le (i := .core (.pset 667 0)) trivial ?_ (c := (∑ j ∈ Finset.range l, (2 ^ j * (nU * 21 + 10) + 7 + 2) + 1)) (by omega)
    have sp : ∀ q, q ≠ 620 → q ≠ 652 → (tick sT).core.ptrs q = s.core.ptrs q := fun q a b => by
      rw [tick_ptrs, z5 q a b]
    simp only [ains_pset, ains_pcopy, ains_pinc, ains_istore, tick_eq]
    let InvT : ℕ → MState → Prop := fun t u => GI s l nU LT R E (2 ^ t) 0 u ∧
      (∀ q, q ∉ RBp → u.core.ptrs q = s.core.ptrs q) ∧
      u.core.ptrs 652 = R + (2 ^ t : ℕ) * nU ∧ u.core.ptrs 655 = E + (2 ^ t : ℕ) ∧
      u.core.ptrs 669 = LT + t * nU ∧ u.core.ptrs 694 = (2 ^ t : ℕ) ∧ u.core.ptrs 667 = t
    refine (Runs.loopV (x := 601) (y := 667) (b := RT) InvT l (fun j => 2 ^ j * (nU * 21 + 10) + 7)
      (fun j hj u hu => ?_) (fun u hu => ?_) _ ?_).mono (fun u hu => ?_) le_rfl
    · obtain ⟨hG, hp, p652, p655, p669, p694, p667⟩ := hu
      refine ⟨by rw [hp 601 (by decide), h601, p667]; push_cast; omega, ?_⟩
      refine (RT_run s l nU LT R E h47 hTab hLT hR hLTR hE j hj (tick u) hG
        (by rw [tick_ptrs, hp 47 (by decide), h47]) (by rw [tick_ptrs, hp 605 (by decide), h605])
        (by rw [tick_ptrs, hp 635 (by decide), h635]) (by rw [tick_ptrs, hp 636 (by decide), h636])
        p652 p655 p669 p694 p667).mono (fun w hw => ?_) le_rfl
      obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hw
      exact ⟨d1, fun q hq => by rw [tick_ptrs, d2 q hq, tick_ptrs, hp q hq], d3, d4, d5, d6, d7⟩
    · obtain ⟨hG, hp, p652, p655, p669, p694, p667⟩ := hu
      rw [hp 601 (by decide), h601, p667]
    · have p10 : sT.core.ptrs 10 = 0 := by rw [z5 10 (by decide) (by decide), h10]
      have p636 : sT.core.ptrs 636 = E := by rw [z5 636 (by decide) (by decide), h636]
      have p631 : sT.core.ptrs 631 = LT := by rw [z5 631 (by decide) (by decide), h631]
      have hEnU : ∀ x : ℕ, x < nU → R + x ≠ E := fun x hx => by
        have : (x : ℤ) < nU := by exact_mod_cast hx
        omega
      refine ⟨⟨z1, z2, z3, z4, fun a ha => ?_, fun v hv x hx => ?_, fun v hv => ?_, fun x hx => absurd hx (by omega)⟩,
        fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : a ≠ E := by rcases ha with ha | ha <;> omega
        have h2 : a < R ∨ R + nU ≤ a := by rcases ha with ha | ha <;> [left; right] <;> omega
        simp [Function.update_apply, p636, h1, z8 a h2]
      · have hv0 : v = 0 := by simpa using hv
        subst hv0
        simp [Function.update_apply, p636, Rv_zero', hEnU x hx, z9 x hx]
      · have hv0 : v = 0 := by simpa using hv
        subst hv0
        simp [Function.update_apply, p636, p10, Ev_zero']
      · simp only [RBp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        simp only [Function.update_apply, if_neg hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, if_neg hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          if_neg hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1, if_neg hq.2.2.2.2.2.2.2.2.2.2.1]
        exact z5 q hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.1
      · simp [Function.update_apply, z6]
      · simp [Function.update_apply, p636]
      · simp [Function.update_apply, p631]
      · simp [Function.update_apply]
      · simp [Function.update_apply]
    · obtain ⟨sT', ⟨⟨g1, g2, g3, g4, g5, g6, g7, -⟩, hp, -⟩, rfl⟩ := hu
      exact ⟨g1, g2, g3, g4, fun q hq => by rw [tick_ptrs, hp q hq], g5, fun v hv => ⟨g6 v hv, g7 v hv⟩⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma TTc_noLoop : TTc.NoLoop := by simp [TTc, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma TTc_steps (y : MState) : TTc.steps y ≤ 12 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [TTc, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
set_option maxHeartbeats 800000 in
lemma TTc_fin (y : MState) (h10 : y.core.ptrs 10 = 0) :
    let u := TTc.fin y
    let a := y.intMem (y.core.ptrs 651)
    let b := y.intMem (y.core.ptrs 642)
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧
    (∀ q, q ≠ 620 → q ≠ 640 → q ≠ 641 → q ≠ 642 → q ≠ 643 → q ≠ 644 → q ≠ 651 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 640 = (if a ≤ 0 then y.core.ptrs 640 else 0) ∧
    u.core.ptrs 641 = (if a ≤ b ∧ b ≤ a then y.core.ptrs 641 else 0) ∧
    u.core.ptrs 642 = y.core.ptrs 642 + 1 ∧ u.core.ptrs 651 = y.core.ptrs 651 + 1 ∧
    u.core.ptrs 620 = y.core.ptrs 620 + 1 := by
  intro u a b
  have E : u = TTc.fin y := rfl
  simp only [TTc, sq, Stmt2.fin, ild, pin, ps, skp, pcp] at E
  by_cases h1 : a ≤ 0 <;> by_cases h2 : a ≤ b <;> by_cases h3 : b ≤ a <;>
    simp [a, b, h10, h1, h2, h3, Function.update_apply] at E ⊢ <;> rw [E] <;>
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun q q1 q2 q3 q4 q5 q6 q7 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (by_cases hq0 : q = 0 <;> simp [Function.update_apply, hq0, q1, q2, q3, q4, q5, q6, q7])
    | simp [Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma PHS_fin (y : MState) (h10 : y.core.ptrs 10 = 0) (h11 : y.core.ptrs 11 = 1) (h45 : y.core.ptrs 45 = 2) :
    let u := PHS.fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.ptrs = y.core.ptrs ∧ u.output = y.output ∧
    u.durations = y.durations ∧ (∀ q, q ≠ 620 → q ≠ 621 → u.core.regs q = y.core.regs q) ∧
    cpx (u.core.regs 620) (u.core.regs 621) = phC (y.core.ptrs 645) := by
  intro u
  have E : u = PHS.fin y := rfl
  simp only [PHS, sq, Stmt2.fin, rcn] at E
  by_cases h1 : y.core.ptrs 645 ≤ 0 <;> by_cases h2 : y.core.ptrs 645 ≤ 1 <;> by_cases h3 : y.core.ptrs 645 ≤ 2 <;>
    simp [h10, h11, h45, h1, h2, h3] at E <;> rw [E] <;>
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun q q1 q2 => by simp [Function.update_apply, q1, q2], ?_⟩ <;>
    simp [phC, h1, h2, h3, cpx] <;> apply Complex.ext <;> simp <;> omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma TTt_noLoop : TTt.NoLoop := by simp [TTt, PHS, ST2, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma TTt_steps (y : MState) : TTt.steps y ≤ 23 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [TTt, PHS, ST2, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma ST2_fin (f : ℕ) (y : MState) (h10 : y.core.ptrs 10 = 0) :
    let u := (ST2 f).fin y
    let c := y.core.ptrs 646
    u.intMem = y.intMem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 646 → u.core.ptrs q = y.core.ptrs q) ∧ u.core.ptrs 646 = c + 2 ∧
    u.core.mem = Function.update (Function.update y.core.mem c
        (if y.core.ptrs f ≤ 0 then y.core.regs 601 else y.core.regs 620)) (c + 1)
        (if y.core.ptrs f ≤ 0 then y.core.regs 601 else y.core.regs 621) := by
  intro u c
  have E : u = (ST2 f).fin y := rfl
  simp only [ST2, sq, Stmt2.fin, rst, pin] at E
  by_cases h1 : y.core.ptrs f ≤ 0 <;> simp [h10, h1] at E <;> rw [E] <;>
    refine ⟨rfl, rfl, rfl, rfl, fun q q1 => by simp [Function.update_apply, q1], by simp [c]; ring, by simp [c, h1]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma TTt_fin (y : MState) (h10 : y.core.ptrs 10 = 0) (h11 : y.core.ptrs 11 = 1) (h45 : y.core.ptrs 45 = 2)
    (h601r : y.core.regs 601 = 0) :
    let u := TTt.fin y
    let e := y.intMem (y.core.ptrs 654)
    let c := y.core.ptrs 646
    u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 645 → q ≠ 646 → q ≠ 647 → q ≠ 654 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 646 = c + 4 ∧ u.core.ptrs 647 = y.core.ptrs 647 + 1 ∧ u.core.ptrs 654 = y.core.ptrs 654 + 1 ∧
    (∀ q, q ≠ 620 → q ≠ 621 → u.core.regs q = y.core.regs q) ∧
    (∀ b, b ≠ c → b ≠ c + 1 → b ≠ c + 2 → b ≠ c + 3 → u.core.mem b = y.core.mem b) ∧
    cpx (u.core.mem c) (u.core.mem (c + 1)) = (if y.core.ptrs 640 ≤ 0 then 0 else phC e) ∧
    cpx (u.core.mem (c + 2)) (u.core.mem (c + 3)) = (if y.core.ptrs 641 ≤ 0 then 0 else phC e) := by
  intro u e c
  set y1 := ains (.integerLoad 645 654) y with hy1
  have hu : u = (pin 647).fin ((pin 654).fin ((ST2 641).fin ((ST2 640).fin (PHS.fin y1)))) := rfl
  have y1p : ∀ q, q ≠ 645 → y1.core.ptrs q = y.core.ptrs q := fun q hq => by simp [hy1, Function.update_apply, hq]
  have y1e : y1.core.ptrs 645 = e := by simp [hy1, e]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := PHS_fin y1 (by rw [y1p 10 (by decide), h10])
    (by rw [y1p 11 (by decide), h11]) (by rw [y1p 45 (by decide), h45])
  set y2 := PHS.fin y1 with hy2
  have y2_10 : y2.core.ptrs 10 = 0 := by rw [a3, y1p 10 (by decide), h10]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ST2_fin 640 y2 y2_10
  set y3 := (ST2 640).fin y2 with hy3
  have y3_10 : y3.core.ptrs 10 = 0 := by rw [b5 10 (by decide), y2_10]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := ST2_fin 641 y3 y3_10
  set y4 := (ST2 641).fin y3 with hy4
  have hu' : u = ains (.core (.pinc 647)) (ains (.core (.pinc 654)) y4) := hu
  have p646 : y2.core.ptrs 646 = c := by rw [a3, y1p 646 (by decide)]
  have p640 : y2.core.ptrs 640 = y.core.ptrs 640 := by rw [a3, y1p 640 (by decide)]
  have p641 : y3.core.ptrs 641 = y.core.ptrs 641 := by rw [b5 641 (by decide), a3, y1p 641 (by decide)]
  have p646' : y3.core.ptrs 646 = c + 2 := by rw [b6, p646]
  have r601 : y2.core.regs 601 = 0 := by rw [a6 601 (by decide) (by decide)]; simp [hy1, h601r]
  have r3 : y3.core.regs = y2.core.regs := b2
  have hph : cpx (y2.core.regs 620) (y2.core.regs 621) = phC e := by rw [a7, y1e]
  have m4 : ∀ b, y4.core.mem b = Function.update (Function.update (Function.update (Function.update y.core.mem c
        (if y.core.ptrs 640 ≤ 0 then 0 else y2.core.regs 620)) (c + 1)
        (if y.core.ptrs 640 ≤ 0 then 0 else y2.core.regs 621)) (c + 2)
        (if y.core.ptrs 641 ≤ 0 then 0 else y2.core.regs 620)) (c + 3)
        (if y.core.ptrs 641 ≤ 0 then 0 else y2.core.regs 621) b := by
    intro b
    rw [c7, b7, p641, p646', r3, p640, p646, r601, a2]
    have e1 : c + 2 + 1 = c + 3 := by ring
    rw [e1]
    simp only [hy1, ains_iload]
  rw [hu']
  refine ⟨?_, ?_, ?_, fun q q1 q2 q3 q4 => ?_, ?_, ?_, ?_, fun q q1 q2 => ?_, fun b h1 h2 h3 h4 => ?_, ?_, ?_⟩
  · simp only [ains_pinc]; rw [c1, b1, a1]; simp [hy1]
  · simp only [ains_pinc]; rw [c3, b3, a4]; simp [hy1]
  · simp only [ains_pinc]; rw [c4, b4, a5]; simp [hy1]
  · simp only [ains_pinc, Function.update_apply, if_neg q3, if_neg q4]
    rw [c5 q q2, b5 q q2, a3, y1p q q1]
  · simp only [ains_pinc, Function.update_apply]; simp; rw [c6, p646']; ring
  · simp only [ains_pinc]; simp; rw [c5 647 (by decide), b5 647 (by decide), a3, y1p 647 (by decide)]
  · simp only [ains_pinc, Function.update_apply]; simp
    rw [c5 654 (by decide), b5 654 (by decide), a3, y1p 654 (by decide)]
  · simp only [ains_pinc]; rw [c2, r3, a6 q q1 q2]; simp [hy1]
  · simp only [ains_pinc]; rw [m4]
    simp [Function.update_apply, h1, h2, h3, h4]
  · simp only [ains_pinc]; rw [m4, m4]
    have n1 : c ≠ c + 3 := by omega
    have n2 : c ≠ c + 2 := by omega
    have n3 : c ≠ c + 1 := by omega
    have n4 : c + 1 ≠ c + 3 := by omega
    have n5 : c + 1 ≠ c + 2 := by omega
    simp only [Function.update_apply, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_true]
    rw [← hph]; split_ifs <;> simp [cpx] <;> rfl
  · simp only [ains_pinc]; rw [m4, m4]
    have n4 : c + 2 ≠ c + 3 := by omega
    simp only [Function.update_apply, if_neg n4, if_true]
    rw [← hph]; split_ifs <;> simp [cpx] <;> rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma flag_step {P : ℕ → Prop} [DecidablePred P] (x : ℕ) {c : Prop} [Decidable c] (hc : c ↔ P x) :
    (if c then (if ∀ x' < x, P x' then (1 : ℤ) else 0) else 0) = if ∀ x' < x + 1, P x' then 1 else 0 := by
  by_cases hp : P x
  · rw [if_pos (hc.2 hp)]
    by_cases h : ∀ x' < x, P x'
    · rw [if_pos h, if_pos]
      intro x' hx'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx' with h1 | rfl
      · exact h x' h1
      · exact hp
    · rw [if_neg h, if_neg]
      intro h'; exact h (fun x' hx' => h' x' (by omega))
  · rw [if_neg (fun h' => hp (hc.1 h')), if_neg]
    intro h'; exact hp (h' x (by omega))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem TTB_run (s : MState) (N nU : ℕ) (R E RT TT : ℤ) (h650 : s.core.ptrs 650 = N) (h605 : s.core.ptrs 605 = nU)
    (h635 : s.core.ptrs 635 = R) (h636 : s.core.ptrs 636 = E) (h632 : s.core.ptrs 632 = RT)
    (h672 : s.core.ptrs 672 = TT) (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) (h45 : s.core.ptrs 45 = 2)
    (h601r : s.core.regs 601 = 0)
    (hRnn : ∀ v < N, ∀ x < nU, 0 ≤ s.intMem (R + v * nU + x)) :
    Runs TTB s (fun u => u.intMem = s.intMem ∧ u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ TTp → u.core.ptrs q = s.core.ptrs q) ∧
      (∀ q, q ≠ 620 → q ≠ 621 → u.core.regs q = s.core.regs q) ∧
      (∀ a, (a < TT ∨ TT + 4 * N ≤ a) → u.core.mem a = s.core.mem a) ∧
      ∀ v : ℕ, v < N →
        cAt u.core.mem (TT + 4 * v) =
          (if ∀ x < nU, s.intMem (R + v * nU + x) = 0 then phC (s.intMem (E + v)) else 0) ∧
        cAt u.core.mem (TT + 4 * v + 2) =
          (if ∀ x < nU, s.intMem (R + v * nU + x) = s.intMem (RT + x) then phC (s.intMem (E + v)) else 0))
      (N * (nU * 14 + 30) + 6) := by
  unfold TTB; simp only [sq]
  refine Runs.ins_le (i := .core (.pcopy 651 635)) trivial ?_ (c := 3 + (N * ((nU * 14 + 28) + 2) + 1)) (by nlinarith)
  refine Runs.ins_le (i := .core (.pcopy 654 636)) trivial ?_ (c := 2 + (N * ((nU * 14 + 28) + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 646 672)) trivial ?_ (c := 1 + (N * ((nU * 14 + 28) + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 647 0)) trivial ?_ (c := (N * ((nU * 14 + 28) + 2) + 1)) (by omega)
  let Inv : ℕ → MState → Prop := fun v t => t.intMem = s.intMem ∧ t.output = s.output ∧
    t.durations = s.durations ∧ (∀ q, q ∉ TTp → t.core.ptrs q = s.core.ptrs q) ∧
    (∀ q, q ≠ 620 → q ≠ 621 → t.core.regs q = s.core.regs q) ∧
    t.core.ptrs 647 = v ∧ t.core.ptrs 651 = R + v * nU ∧ t.core.ptrs 654 = E + v ∧ t.core.ptrs 646 = TT + 4 * v ∧
    (∀ b, (b < TT ∨ TT + 4 * v ≤ b) → t.core.mem b = s.core.mem b) ∧
    ∀ v' : ℕ, v' < v →
      cAt t.core.mem (TT + 4 * v') =
        (if ∀ x < nU, s.intMem (R + v' * nU + x) = 0 then phC (s.intMem (E + v')) else 0) ∧
      cAt t.core.mem (TT + 4 * v' + 2) =
        (if ∀ x < nU, s.intMem (R + v' * nU + x) = s.intMem (RT + x) then phC (s.intMem (E + v')) else 0)
  have h0 : Inv 0 (ains (.core (.pset 647 0)) (ains (.core (.pcopy 646 672)) (ains (.core (.pcopy 654 636))
      (ains (.core (.pcopy 651 635)) s)))) := by
    refine ⟨by simp, by simp, by simp, fun q hq => ?_, fun q _ _ => by simp, by simp, by simp [h635],
      by simp [h636], by simp [h672], fun b _ => by simp, fun v' hv' => absurd hv' (by omega)⟩
    simp only [TTp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hq
    simp [Function.update_apply, a8, a9, a10, a11]
  refine (Runs.forLoop (x := 650) (y := 647) (b := TTv) Inv N (nU * 14 + 28)
    (fun v t ht => ⟨by rw [ht.2.2.2.1 650 (by decide), h650], ht.2.2.2.2.2.1⟩)
    (fun v hv t ht => ?_) _ h0).mono (fun u hu => ?_) le_rfl
  · obtain ⟨ti, tO, td, tp, tr, t647, t651, t654, t646, tm1, tm2⟩ := ht
    show Runs (.seq (ps 640 1) (.seq (ps 641 1) (.seq (pcp 642 632) (.seq (ps 620 0)
      (.seq (.loop 605 620 TTc) TTt))))) _ _ _
    refine Runs.ins_le (i := .core (.pset 640 1)) trivial ?_ (c := 3 + ((nU * (12 + 2) + 1) + 23)) (by omega)
    refine Runs.ins_le (i := .core (.pset 641 1)) trivial ?_ (c := 2 + ((nU * (12 + 2) + 1) + 23)) (by omega)
    refine Runs.ins_le (i := .core (.pcopy 642 632)) trivial ?_ (c := 1 + ((nU * (12 + 2) + 1) + 23)) (by omega)
    refine Runs.ins_le (i := .core (.pset 620 0)) trivial ?_ (c := ((nU * (12 + 2) + 1) + 23)) (by omega)
    have hv' : (v : ℤ) < N := by exact_mod_cast hv
    let J : ℕ → MState → Prop := fun x w => w.intMem = s.intMem ∧ w.core.mem = t.core.mem ∧
      w.core.regs = t.core.regs ∧ w.output = t.output ∧ w.durations = t.durations ∧
      (∀ q, q ≠ 620 → q ≠ 640 → q ≠ 641 → q ≠ 642 → q ≠ 643 → q ≠ 644 → q ≠ 651 →
        w.core.ptrs q = t.core.ptrs q) ∧
      w.core.ptrs 620 = x ∧ w.core.ptrs 651 = R + v * nU + x ∧ w.core.ptrs 642 = RT + x ∧
      w.core.ptrs 640 = (if ∀ x' < x, s.intMem (R + v * nU + x') = 0 then 1 else 0) ∧
      w.core.ptrs 641 = (if ∀ x' < x, s.intMem (R + v * nU + x') = s.intMem (RT + x') then 1 else 0)
    have hJ0 : J 0 (ains (.core (.pset 620 0)) (ains (.core (.pcopy 642 632)) (ains (.core (.pset 641 1))
        (ains (.core (.pset 640 1)) (tick t))))) := by
      refine ⟨by simp [ti], by simp, by simp, by simp, by simp, fun q q1 q2 q3 q4 _ _ _ => ?_, by simp,
        by simp [t651], ?_, by simp, by simp⟩
      · simp [Function.update_apply, q1, q2, q3, q4]
      · simp [tp 632 (by decide), h632]
    refine Runs.seq_le (Runs.forLoop (x := 605) (y := 620) (b := TTc) J nU 12
      (fun x w hw => ⟨by rw [hw.2.2.2.2.2.1 605 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), tp 605 (by decide), h605], hw.2.2.2.2.2.2.1⟩)
      (fun x hx w hw => ?_) _ hJ0) (fun w2 hw2 => ?_) le_rfl
    · obtain ⟨wi, wm, wr, wo, wd, wp, w620, w651, w642, w640, w641⟩ := hw
      have w10 : (tick w).core.ptrs 10 = 0 := by
        rw [tick_ptrs, wp 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          tp 10 (by decide), h10]
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := TTc_fin (tick w) w10
      refine Runs.of_fin TTc_noLoop ?_ (TTc_steps _)
      have ha : (tick w).intMem ((tick w).core.ptrs 651) = s.intMem (R + v * nU + x) := by
        rw [tick_intMem, wi, tick_ptrs, w651]
      have hb : (tick w).intMem ((tick w).core.ptrs 642) = s.intMem (RT + x) := by
        rw [tick_intMem, wi, tick_ptrs, w642]
      have hnn := hRnn v hv x hx
      refine ⟨by rw [tick_intMem, c1, tick_intMem, wi], by rw [tick_mem, c2, tick_mem, wm],
        by rw [tick_regs, c3, tick_regs, wr], by simp only [tick] at c4 ⊢; rw [c4, wo],
        by simp only [tick] at c5 ⊢; rw [c5, wd], fun q q1 q2 q3 q4 q5 q6 q7 => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [tick_ptrs, c6 q q1 q2 q3 q4 q5 q6 q7, tick_ptrs, wp q q1 q2 q3 q4 q5 q6 q7]
      · rw [tick_ptrs, c11, tick_ptrs, w620]; push_cast; ring
      · rw [tick_ptrs, c10, tick_ptrs, w651]; push_cast; ring
      · rw [tick_ptrs, c9, tick_ptrs, w642]; push_cast; ring
      · rw [tick_ptrs, c7, ha, tick_ptrs, w640]
        exact flag_step (P := fun x' => s.intMem (R + v * nU + x') = 0) x (by constructor <;> intro h <;> omega)
      · rw [tick_ptrs, c8, ha, hb, tick_ptrs, w641]
        exact flag_step (P := fun x' => s.intMem (R + v * nU + x') = s.intMem (RT + x')) x
          (by constructor <;> intro h <;> omega)
    · obtain ⟨sT, ⟨wi, wm, wr, wo, wd, wp, -, w651, -, w640, w641⟩, rfl⟩ := hw2
      have hq7 : ∀ q, q ≠ 620 → q ≠ 640 → q ≠ 641 → q ≠ 642 → q ≠ 643 → q ≠ 644 → q ≠ 651 →
          (tick sT).core.ptrs q = t.core.ptrs q := by
        intro q a1 a2 a3 a4 a5 a6 a7
        rw [tick_ptrs, wp q a1 a2 a3 a4 a5 a6 a7]
      have y10 : (tick sT).core.ptrs 10 = 0 := by rw [hq7 10 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), tp 10 (by decide), h10]
      have y11 : (tick sT).core.ptrs 11 = 1 := by rw [hq7 11 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), tp 11 (by decide), h11]
      have y45 : (tick sT).core.ptrs 45 = 2 := by rw [hq7 45 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), tp 45 (by decide), h45]
      have y601 : (tick sT).core.regs 601 = 0 := by
        rw [tick_regs, wr, tr 601 (by decide) (by decide), h601r]
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := TTt_fin (tick sT) y10 y11 y45 y601
      refine Runs.of_fin TTt_noLoop ?_ (TTt_steps _)
      have hc : (tick sT).core.ptrs 646 = TT + 4 * v := by
        rw [tick_ptrs, wp 646 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          t646]
      have he : (tick sT).intMem ((tick sT).core.ptrs 654) = s.intMem (E + v) := by
        rw [tick_intMem, wi, tick_ptrs, wp 654 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), t654]
      rw [hc, he] at c10 c11
      rw [hc] at c5 c9
      have m0 : ∀ b, (tick sT).core.mem b = t.core.mem b := fun b => by rw [tick_mem, wm]
      have hvN : (0 : ℤ) ≤ v := by positivity
      refine ⟨by rw [tick_intMem, c1, tick_intMem, wi], by simp only [tick] at c2 ⊢; rw [c2, wo, tO],
        by simp only [tick] at c3 ⊢; rw [c3, wd, td], fun q hq => ?_, fun q q1 q2 => ?_, ?_, ?_, ?_, ?_,
        fun b hb => ?_, fun v' hv'' => ?_⟩
      · have : q ≠ 645 ∧ q ≠ 646 ∧ q ≠ 647 ∧ q ≠ 654 ∧ q ≠ 620 ∧ q ≠ 640 ∧ q ≠ 641 ∧ q ≠ 642 ∧ q ≠ 643 ∧
            q ≠ 644 ∧ q ≠ 651 := by
          simp only [TTp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq; omega
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := this
        rw [tick_ptrs, c4 q a1 a2 a3 a4, hq7 q a5 a6 a7 a8 a9 a10 a11, tp q hq]
      · rw [tick_regs, c8 q q1 q2, tick_regs, wr, tr q q1 q2]
      · rw [tick_ptrs, c6, tick_ptrs, wp 647 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), t647]; push_cast; ring
      · rw [tick_ptrs, c4 651 (by decide) (by decide) (by decide) (by decide), tick_ptrs, w651]; push_cast; ring
      · rw [tick_ptrs, c7, tick_ptrs, wp 654 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), t654]; push_cast; ring
      · rw [tick_ptrs, c5]; push_cast; ring
      · push_cast at hb
        rw [tick_mem, c9 b (by omega) (by omega) (by omega) (by omega), m0, tm1 b (by omega)]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hv'' with h | rfl
        · have h' : (v' : ℤ) < v := by exact_mod_cast h
          obtain ⟨e1, e2⟩ := tm2 v' h
          have hv0 : (0 : ℤ) ≤ v' := by positivity
          refine ⟨?_, ?_⟩
          · rw [← e1]; unfold cAt
            rw [tick_mem, c9 _ (by omega) (by omega) (by omega) (by omega), c9 _ (by omega) (by omega) (by omega)
              (by omega), m0, m0]
          · rw [← e2]; unfold cAt
            rw [tick_mem, c9 _ (by omega) (by omega) (by omega) (by omega), c9 _ (by omega) (by omega) (by omega)
              (by omega), m0, m0]
        · have e3 : TT + 4 * (v' : ℤ) + 2 + 1 = TT + 4 * v' + 3 := by ring
          refine ⟨?_, ?_⟩
          · unfold cAt; rw [tick_mem, c10, tick_ptrs, w640]
            split_ifs <;> simp_all
          · unfold cAt; rw [tick_mem, e3, c11, tick_ptrs, w641]
            split_ifs <;> simp_all
  · obtain ⟨sT, ⟨ti, tO, td, tp, tr, -, -, -, -, tm1, tm2⟩, rfl⟩ := hu
    exact ⟨by rw [tick_intMem, ti], by simp only [tick]; exact tO, by simp only [tick]; exact td,
      fun q hq => by rw [tick_ptrs, tp q hq], fun q a1 a2 => by rw [tick_regs, tr q a1 a2],
      fun b hb => by rw [tick_mem, tm1 b hb], fun v hv => tm2 v hv⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CFa_noLoop : CFa.NoLoop := by simp [CFa, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CFa_steps (y : MState) : CFa.steps y ≤ 16 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [CFa, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CFa_fin (y : MState) (k : ℕ) (h18 : y.core.ptrs 18 = 3 * k + 3) (h601r : y.core.regs 601 = 0) :
    let u := CFa.fin y
    let q := y.intMem (y.core.ptrs 621)
    let c := y.core.ptrs 648
    u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ p, p ∉ CFp → u.core.ptrs p = y.core.ptrs p) ∧
    u.core.ptrs 620 = y.core.ptrs 620 + 1 ∧ u.core.ptrs 621 = y.core.ptrs 621 + 1 ∧
    u.core.ptrs 648 = c + 2 ∧
    (∀ p, p ≠ 611 → p ≠ 612 → p ≠ 613 → p ≠ 614 → u.core.regs p = y.core.regs p) ∧
    u.core.mem = Function.update (Function.update y.core.mem c
      (y.core.regs 600 * y.core.mem (q + 3 * k + 2))) (c + 1) (-(y.core.regs 600 * y.core.mem (q + 3 * k + 1))) := by
  intro u q c
  have E : u = CFa.fin y := rfl
  simp only [CFa, sq, Stmt2.fin, pin, pde, pad, ild, rld, rmu, rsu, rst] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, by rw [E]; simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [CFp, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨a1, a2, a3, a4, a5⟩ := hp
    rw [E]; simp [Function.update_apply, a1, a2, a3, a4, a5]
  · rw [E]; simp [Function.update_apply]
  · rw [E]; simp [Function.update_apply]
  · rw [E]; simp [Function.update_apply, c]; ring
  · intro p a1 a2 a3 a4; rw [E]; simp [Function.update_apply, a1, a2, a3, a4]
  · rw [E]; simp [Function.update_apply, h18, h601r, q, c]
    have e3 : y.intMem (y.core.ptrs 621) + (3 * (k : ℤ) + 3) - 1 = y.intMem (y.core.ptrs 621) + 3 * k + 2 := by ring
    have e4 : y.intMem (y.core.ptrs 621) + 3 * (k : ℤ) + 2 - 1 = y.intMem (y.core.ptrs 621) + 3 * k + 1 := by ring
    rw [e3, e4]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem CFB_run (s : MState) (k l : ℕ) (LC CF : ℤ) (β : ℝ) (h600 : s.core.ptrs 600 = LC)
    (h601 : s.core.ptrs 601 = l) (h679 : s.core.ptrs 679 = CF) (h18 : s.core.ptrs 18 = 3 * k + 3)
    (h600r : s.core.regs 600 = β) (h601r : s.core.regs 601 = 0)
    (hd : ∀ a < l, s.intMem (LC + a) + 3 * k + 2 < CF) :
    Runs CFB s (fun u => u.intMem = s.intMem ∧ u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ CFp → u.core.ptrs q = s.core.ptrs q) ∧
      (∀ q, q ≠ 611 → q ≠ 612 → q ≠ 613 → q ≠ 614 → u.core.regs q = s.core.regs q) ∧
      (∀ a, (a < CF ∨ CF + 2 * l ≤ a) → u.core.mem a = s.core.mem a) ∧
      ∀ a : ℕ, a < l → u.core.mem (CF + 2 * a) = β * s.core.mem (s.intMem (LC + a) + 3 * k + 2) ∧
        u.core.mem (CF + 2 * a + 1) = -(β * s.core.mem (s.intMem (LC + a) + 3 * k + 1)))
      (l * 18 + 6) := by
  unfold CFB; simp only [sq]
  refine Runs.ins_le (i := .core (.pcopy 621 600)) trivial ?_ (c := 2 + (l * (16 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 620 0)) trivial ?_ (c := 1 + (l * (16 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 648 679)) trivial ?_ (c := (l * (16 + 2) + 1)) (by omega)
  let Inv : ℕ → MState → Prop := fun a t => t.intMem = s.intMem ∧ t.output = s.output ∧
    t.durations = s.durations ∧ (∀ q, q ∉ CFp → t.core.ptrs q = s.core.ptrs q) ∧
    (∀ q, q ≠ 611 → q ≠ 612 → q ≠ 613 → q ≠ 614 → t.core.regs q = s.core.regs q) ∧
    t.core.ptrs 620 = a ∧ t.core.ptrs 621 = LC + a ∧ t.core.ptrs 648 = CF + 2 * a ∧
    (∀ b, (b < CF ∨ CF + 2 * a ≤ b) → t.core.mem b = s.core.mem b) ∧
    ∀ a' : ℕ, a' < a → t.core.mem (CF + 2 * a') = β * s.core.mem (s.intMem (LC + a') + 3 * k + 2) ∧
        t.core.mem (CF + 2 * a' + 1) = -(β * s.core.mem (s.intMem (LC + a') + 3 * k + 1))
  have h0 : Inv 0 (ains (.core (.pcopy 648 679)) (ains (.core (.pset 620 0)) (ains (.core (.pcopy 621 600)) s))) := by
    refine ⟨by simp, by simp, by simp, fun q hq => ?_, fun q _ _ _ _ => by simp, by simp, by simp [h600],
      by simp [h679], fun b _ => by simp, fun a' ha' => absurd ha' (by omega)⟩
    simp only [CFp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨a1, a2, a3, a4, a5⟩ := hq
    simp [Function.update_apply, a3, a4, a5]
  refine (Runs.forLoop (x := 601) (y := 620) (b := CFa) Inv l 16
    (fun a t ht => ⟨by rw [ht.2.2.2.1 601 (by decide), h601], ht.2.2.2.2.2.1⟩)
    (fun a ha t ht => ?_) _ h0).mono (fun u hu => ?_) le_rfl
  · obtain ⟨ti, tO, td, tp, tr, t620, t621, t648, tm1, tm2⟩ := ht
    have t18 : (tick t).core.ptrs 18 = 3 * k + 3 := by rw [tick_ptrs, tp 18 (by decide), h18]
    have t601 : (tick t).core.regs 601 = 0 := by rw [tick_regs, tr 601 (by decide) (by decide) (by decide) (by decide), h601r]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := CFa_fin (tick t) k t18 t601
    refine Runs.of_fin CFa_noLoop ?_ (CFa_steps _)
    have hq : (tick t).intMem ((tick t).core.ptrs 621) = s.intMem (LC + a) := by
      rw [tick_intMem, ti, tick_ptrs, t621]
    have hβ : (tick t).core.regs 600 = β := by
      rw [tick_regs, tr 600 (by decide) (by decide) (by decide) (by decide), h600r]
    have ha' : (a : ℤ) < l := by exact_mod_cast ha
    have hda := hd a ha
    have hLCa : 0 ≤ (a : ℤ) := by positivity
    refine ⟨by rw [tick_intMem, c1, tick_intMem, ti], by simp only [tick] at c2 ⊢; rw [c2, tO],
      by simp only [tick] at c3 ⊢; rw [c3, td], fun q hq => ?_, fun q a1 a2 a3 a4 => ?_, ?_, ?_, ?_,
      fun b hb => ?_, fun a' ha' => ?_⟩
    · rw [tick_ptrs, c4 q hq, tick_ptrs, tp q hq]
    · rw [tick_regs, c8 q a1 a2 a3 a4, tick_regs, tr q a1 a2 a3 a4]
    · rw [tick_ptrs, c5, tick_ptrs, t620]; push_cast; ring
    · rw [tick_ptrs, c6, tick_ptrs, t621]; push_cast; ring
    · rw [tick_ptrs, c7, tick_ptrs, t648]; push_cast; ring
    · rw [tick_mem, c9, tick_ptrs, t648, Function.update_apply, Function.update_apply,
        if_neg (by push_cast at hb; omega), if_neg (by push_cast at hb; omega), tick_mem, tm1 b (by omega)]
    · rw [tick_mem, c9, hq, hβ, tick_ptrs, t648, tick_mem,
        tm1 _ (Or.inl (by omega)), tm1 _ (Or.inl (by omega))]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha' with h | rfl
      · have h' : (a' : ℤ) < a := by exact_mod_cast h
        obtain ⟨e1, e2⟩ := tm2 a' h
        refine ⟨?_, ?_⟩
        · rw [Function.update_apply, Function.update_apply, if_neg (by omega), if_neg (by omega), e1]
        · rw [Function.update_apply, Function.update_apply, if_neg (by omega), if_neg (by omega), e2]
      · refine ⟨?_, ?_⟩
        · rw [Function.update_apply, Function.update_apply, if_neg (by omega), if_pos rfl]
        · rw [Function.update_apply, if_pos rfl]
  · obtain ⟨sT, ⟨ti, tO, td, tp, tr, -, -, -, tm1, tm2⟩, rfl⟩ := hu
    exact ⟨by rw [tick_intMem, ti], by simp only [tick]; exact tO, by simp only [tick]; exact td,
      fun q hq => by rw [tick_ptrs, tp q hq], fun q a1 a2 a3 a4 => by rw [tick_regs, tr q a1 a2 a3 a4],
      fun b hb => by rw [tick_mem, tm1 b hb], fun a ha => tm2 a ha⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma kM_congr (l N : ℕ) (c c' : ℕ → ℂ) (sg sg' : ℕ → ℕ → ℝ) (τ : ℕ → ℕ → ℕ)
    (hτ : ∀ w < N, ∀ i < l, τ w i < N) (hc : ∀ i < l, c i = c' i)
    (hs : ∀ w < N, ∀ i < l, sg w i = sg' w i) :
    ∀ j, ∀ w < N, kM l c sg τ j w = kM l c' sg' τ j w := by
  intro j
  induction j with
  | zero => intro w _; rfl
  | succ j ih =>
    intro w hw
    show ∑ i ∈ Finset.range l, c i * (sg w i : ℂ) * kM l c sg τ j (τ w i) =
      ∑ i ∈ Finset.range l, c' i * (sg' w i : ℂ) * kM l c' sg' τ j (τ w i)
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [hc i hi', hs w hw i hi', ih _ (hτ w hw i hi')]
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m3 (k : ℕ) : (t3 k).length = (PRE18b k).len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m4 (k : ℕ) : (t4 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m5 : t5.length = 2 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m7 (k : ℕ) : (t7 k).length = 1 := rfl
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_foldl_congr {α β : Type*} (f g : β → α → β) (L : List α) (h : ∀ x ∈ L, ∀ b, f b x = g b x) (b : β) :
    L.foldl f b = L.foldl g b := by
  induction L generalizing b with
  | nil => rfl
  | cons a L ih =>
    rw [List.foldl_cons, List.foldl_cons, h a List.mem_cons_self b]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_log {v l : ℕ} (h0 : v ≠ 0) (hv : v < 2 ^ l) :
    Nat.log 2 v < l ∧ 2 ^ Nat.log 2 v ≤ v ∧ v - 2 ^ Nat.log 2 v < v := by
  have hp : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 h0
  have ht : Nat.log 2 v < l := by
    by_contra hc
    have : 2 ^ l ≤ 2 ^ Nat.log 2 v := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have := Nat.one_le_two_pow (n := Nat.log 2 v)
  exact ⟨ht, hp, by omega⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_Rv0 (lm : ℤ → ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (u : ℕ) : Rv lm lt 0 u = 0 := by
  rw [Rv]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_Ev0 (lm ph : ℤ → ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (nU : ℕ) : Ev lm ph lt nU 0 = 0 := by
  rw [Ev]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_Rv_eq (lm : ℤ → ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (v u : ℕ) (h0 : v ≠ 0) :
    Rv lm lt v u = lm (Rv lm lt (v - 2 ^ Nat.log 2 v) u) (lt (Nat.log 2 v) u) := by
  rw [Rv, dif_neg h0]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_Ev_eq (lm ph : ℤ → ℤ → ℤ) (lt : ℕ → ℕ → ℤ) (nU v : ℕ) (h0 : v ≠ 0) :
    Ev lm ph lt nU v = (Ev lm ph lt nU (v - 2 ^ Nat.log 2 v) +
      ∑ u ∈ Finset.range nU, ph (Rv lm lt (v - 2 ^ Nat.log 2 v) u) (lt (Nat.log 2 v) u)) % 4 := by
  rw [Ev, dif_neg h0]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_Rv_congr (lm lm' : ℤ → ℤ → ℤ) (lt lt' : ℕ → ℕ → ℤ) (l u : ℕ)
    (hlm : ∀ a b, 0 ≤ a → a ≤ 3 → 0 ≤ b → b ≤ 3 → lm a b = lm' a b ∧ 0 ≤ lm a b ∧ lm a b ≤ 3)
    (hlt : ∀ t < l, lt t u = lt' t u ∧ 0 ≤ lt t u ∧ lt t u ≤ 3) :
    ∀ v, v < 2 ^ l → Rv lm lt v u = Rv lm' lt' v u ∧ 0 ≤ Rv lm lt v u ∧ Rv lm lt v u ≤ 3 := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv
  by_cases h0 : v = 0
  · subst h0; rw [lf_Rv0, lf_Rv0]; simp
  · obtain ⟨ht, hp, hlt'⟩ := lf_log h0 hv
    rw [lf_Rv_eq _ _ _ _ h0, lf_Rv_eq _ _ _ _ h0]
    obtain ⟨i1, i2, i3⟩ := ih _ hlt' (by omega)
    obtain ⟨j1, j2, j3⟩ := hlt _ ht
    obtain ⟨k1, k2, k3⟩ := hlm _ _ i2 i3 j2 j3
    rw [← i1, ← j1]
    exact ⟨k1, k2, k3⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_Ev_congr (lm lm' ph ph' : ℤ → ℤ → ℤ) (lt lt' : ℕ → ℕ → ℤ) (l nU : ℕ)
    (hlm : ∀ a b, 0 ≤ a → a ≤ 3 → 0 ≤ b → b ≤ 3 → lm a b = lm' a b ∧ 0 ≤ lm a b ∧ lm a b ≤ 3)
    (hph : ∀ a b, 0 ≤ a → a ≤ 3 → 0 ≤ b → b ≤ 3 → ph a b = ph' a b)
    (hlt : ∀ t < l, ∀ u < nU, lt t u = lt' t u ∧ 0 ≤ lt t u ∧ lt t u ≤ 3) :
    ∀ v, v < 2 ^ l → Ev lm ph lt nU v = Ev lm' ph' lt' nU v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv
  by_cases h0 : v = 0
  · subst h0; rw [lf_Ev0, lf_Ev0]
  · obtain ⟨ht, hp, hlt'⟩ := lf_log h0 hv
    rw [lf_Ev_eq _ _ _ _ _ h0, lf_Ev_eq _ _ _ _ _ h0, ih _ hlt' (by omega)]
    congr 2
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu := Finset.mem_range.1 hu
    obtain ⟨i1, i2, i3⟩ := lf_Rv_congr lm lm' lt lt' l u hlm (fun t htl => hlt t htl u hu) (v - 2 ^ Nat.log 2 v) (by omega)
    obtain ⟨j1, j2, j3⟩ := hlt _ ht u hu
    rw [← i1, ← j1, hph _ _ i2 i3 j2 j3]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_csR (a b a' b' : ℕ → ℤ) (nU : ℕ) (h : ∀ u < nU, a u = a' u ∧ b u = b' u) :
    csR a b nU = csR a' b' nU := by
  unfold csR
  apply lf_foldl_congr
  intro u hu r
  have := h u (List.mem_range.1 hu)
  rw [this.1, this.2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_sgR (bit bit' : ℕ → ℤ) (cs cs' : ℕ → ℝ) (i l : ℕ) (h : ∀ j < l, bit j = bit' j ∧ cs j = cs' j) :
    sgR bit cs i l = sgR bit' cs' i l := by
  unfold sgR
  apply lf_foldl_congr
  intro j hj r
  have hj := (List.mem_filter.1 hj).1
  have := h j (List.mem_range.1 hj)
  rw [this.1, this.2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_ncG (l N : ℕ) (c c' : ℕ → ℂ) (sg sg' : ℕ → ℕ → ℝ) (τ : ℕ → ℕ → ℕ) (T T' : ℕ → ℂ)
    (hτ : ∀ w < N, ∀ i < l, τ w i < N) (hc : ∀ i < l, c i = c' i)
    (hs : ∀ w < N, ∀ i < l, sg w i = sg' w i) (hT : ∀ v < N, T v = T' v) :
    ncG l N c sg τ T = ncG l N c' sg' τ T' := by
  funext j
  unfold ncG
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv := Finset.mem_range.1 hv
  rw [kM_congr l N c c' sg sg' τ hτ hc hs j v hv, hT v hv]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_tau {w i l : ℕ} (hw : w < 2 ^ l) (hi : i < l) :
    tauF w i < 2 ^ l ∧ ((tauF w i : ℕ) : ℤ) = (if w / 2 ^ i % 2 = 1 then (w : ℤ) - 2 ^ i else (w : ℤ) + 2 ^ i) := by
  have hp : 0 < 2 ^ i := by positivity
  have hd := Nat.div_add_mod w (2 ^ i)
  have hm := Nat.mod_lt w hp
  have hpl : 2 ^ l = 2 ^ i * 2 ^ (l - i) := by rw [← pow_add]; congr 1; omega
  have hq : w / 2 ^ i < 2 ^ (l - i) := by
    rw [Nat.div_lt_iff_lt_mul hp, mul_comm, ← hpl]; exact hw
  have he : 2 ∣ 2 ^ (l - i) := dvd_pow_self 2 (by omega)
  unfold tauF
  generalize w / 2 ^ i = q at *
  generalize w % 2 ^ i = r at *
  generalize 2 ^ (l - i) = T at *
  rw [hpl]
  push_cast
  split_ifs with hb
  · have h1 : 1 ≤ q := by omega
    have : 2 ^ i ≤ w := by
      have := Nat.mul_le_mul_left (2 ^ i) h1; omega
    refine ⟨by rw [← hpl]; omega, by push_cast [this]; ring⟩
  · obtain ⟨c, hc⟩ := he
    have h2 : q + 2 ≤ T := by omega
    have h3 : 2 ^ i * (q + 2) ≤ 2 ^ i * T := Nat.mul_le_mul_left _ h2
    refine ⟨by nlinarith, by ring⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_idx (a b n m : ℕ) (ha : a < n) (hb : b < m) : (a : ℤ) * m + b < (n : ℤ) * m := by
  have h := Nat.mul_le_mul_right m (show a + 1 ≤ n from ha)
  have h3 : ((a : ℤ) + 1) * m ≤ (n : ℤ) * m := by exact_mod_cast h
  have : (b : ℤ) < m := by exact_mod_cast hb
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_idxP (w i l : ℕ) (hw : w < 2 ^ l) (hi : i < l) : (w : ℤ) * l + i < 2 ^ l * l := by
  have := lf_idx w i (2 ^ l) l hw hi; push_cast at this; exact this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_tab_rng {im : ℤ → ℤ} (hTab : LindbladStructLearn.Mach.A1.Tab im) (a b : ℤ) (ha0 : 0 ≤ a) (ha : a ≤ 3)
    (hb0 : 0 ≤ b) (hb : b ≤ 3) :
    0 ≤ im (4 + 4 * a + b) ∧ im (4 + 4 * a + b) ≤ 3 := by
  have h := hTab ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩
  have ea : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
  have eb : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
  simp only [ea, eb] at h
  rw [h.1]
  refine ⟨by positivity, ?_⟩
  have := (LindbladStructLearn.letterMul ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩).isLt; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma lf_ite {P P' : Prop} [Decidable P] [Decidable P'] {a a' : ℂ} (h : P ↔ P') (he : a = a') :
    (if P then a else 0) = (if P' then a' else 0) := if_congr h he rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem LEAF_tail (s s4 : MState) (k l m nU : ℕ) (LC rA W BT : ℤ) (β : ℝ) (U qs : List ℤ)
    (hU : uniL s.intMem rA LC l = U) (hnUe : U.length = nU) (hqs' : qsL s.intMem LC l = qs)
    (hqget : ∀ a < l, qs[a]! = s.intMem (LC + a)) (hqmem : ∀ a < l, qs[a]! ∈ qs)
    (hmem : ∀ q ∈ qs, q + 3 * k + 2 < W)
    (hltR : ∀ t < l, ∀ x, 0 ≤ ltF s.intMem k qs U t x ∧ ltF s.intMem k qs U t x ≤ 3)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem) (hW : 36 ≤ W) (hLC : 0 ≤ LC ∧ LC + l ≤ W)
    (hBT : W + nU + (l + 1) * nU = BT)
    (e600 : s4.core.ptrs 600 = LC) (e601 : s4.core.ptrs 601 = l) (e605 : s4.core.ptrs 605 = nU)
    (e631 : s4.core.ptrs 631 = W + nU) (e632 : s4.core.ptrs 632 = W + nU + l * nU) (e633 : s4.core.ptrs 633 = BT)
    (e650 : s4.core.ptrs 650 = 2 ^ l) (e502 : s4.core.ptrs 502 = m) (e10 : s4.core.ptrs 10 = 0)
    (e11 : s4.core.ptrs 11 = 1) (e18 : s4.core.ptrs 18 = 3 * k + 3) (e45 : s4.core.ptrs 45 = 2)
    (e47 : s4.core.ptrs 47 = 4)
    (e634 : s4.core.ptrs 634 = BT + 2 ^ l * l) (e635 : s4.core.ptrs 635 = BT + 2 * (2 ^ l * l))
    (e636 : s4.core.ptrs 636 = BT + 2 * (2 ^ l * l) + 2 ^ l * nU)
    (e670 : s4.core.ptrs 670 = W) (e671 : s4.core.ptrs 671 = W + 2 * 2 ^ l) (e672 : s4.core.ptrs 672 = W + 4 * 2 ^ l)
    (e673 : s4.core.ptrs 673 = W + 8 * 2 ^ l) (e674 : s4.core.ptrs 674 = W + 8 * 2 ^ l + 2 ^ l * l)
    (e675 : s4.core.ptrs 675 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l)
    (e676 : s4.core.ptrs 676 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 2 * m)
    (e677 : s4.core.ptrs 677 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 4 * m)
    (e678 : s4.core.ptrs 678 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m)
    (e679 : s4.core.ptrs 679 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m + l * l)
    (r601 : s4.core.regs 601 = 0) (r600 : s4.core.regs 600 = β)
    (bI4 : ∀ a, a < W → s4.intMem a = s.intMem a)
    (lt2 : ∀ a < l, ∀ i < nU, s4.intMem (W + nU + a * nU + i) = ltF s.intMem k qs U a i)
    (rt2 : ∀ i < nU, s4.intMem (W + nU + l * nU + i) = rtF s.intMem k rA U i)
    (i3b : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s4.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (bM4 : ∀ a, a < W → s4.core.mem a = s.core.mem a) :
    Runs (sq [CSB, TGSG, RBL, TTB, CFB, MOB]) s4 (fun u => u.output = s4.output ∧ u.durations = s4.durations ∧
      (∀ q, q ∉ CSp → q ∉ TGSGp → q ∉ RBp → q ∉ TTp → q ∉ CFp → q ∉ MOBp → u.core.ptrs q = s4.core.ptrs q) ∧
      (∀ q, q ∉ MOBr → q ≠ 610 → q ≠ 611 → q ≠ 612 → q ≠ 613 → q ≠ 614 → q ≠ 620 → q ≠ 621 →
        u.core.regs q = s4.core.regs q) ∧
      (∀ a, (a < BT + 2 ^ l * l ∨ BT + 2 * (2 ^ l * l) + 2 ^ l * nU + 2 ^ l ≤ a) → u.intMem a = s4.intMem a) ∧
      (∀ a, (a < W ∨ W + LEAFm l m ≤ a) → u.core.mem a = s4.core.mem a) ∧
      cpx (u.core.regs 602) (u.core.regs 603) = leafVal s.intMem s.core.mem k l m β rA LC)
      ((l * (l * (nU * 15 + 12) + 8) + 8) + ((2 ^ l * (l * (l * 10 + 30) + 10) + 6) +
        ((2 ^ l * (nU * 22 + 12) + l * 12 + nU * 5 + 20) + ((2 ^ l * (nU * 14 + 30) + 6) + ((l * 18 + 6) +
        (2 ^ l * (l * 16 + 40 + TMcost l (2 ^ l) m) + 6)))))) := by
  have hN1 : (1 : ℤ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hNl : (0 : ℤ) ≤ 2 ^ l * l := by positivity
  have hNn : (0 : ℤ) ≤ 2 ^ l * nU := by positivity
  have hln : (0 : ℤ) ≤ (l : ℤ) * nU := by positivity
  have hll : (0 : ℤ) ≤ (l : ℤ) * l := by positivity
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have el1 : ((l : ℤ) + 1) * nU = l * nU + nU := by ring
  have hln1 : (0 : ℤ) ≤ ((l : ℤ) + 1) * nU := by positivity
  have hLm : (8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m + l * l + 2 * l : ℤ) = (LEAFm l m : ℤ) := by
    unfold LEAFm; push_cast; ring
  have hnU0 : (0 : ℤ) ≤ nU := by positivity
  have hl0 : (0 : ℤ) ≤ l := by positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hWBT : W ≤ BT := by
    have : (0:ℤ) ≤ nU := by positivity
    linarith
  simp only [sq]
  
  refine Runs.seq_le (CSB_run s4 l nU (W + nU) (W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m)
    e601 e605 e631 e678 e10 r601) (fun s5 h5 => ?_) le_rfl
  obtain ⟨i5, o5, d5, p5, r5, m5a, m5b⟩ := h5
  have g5 : ∀ q, q ∉ CSp → s5.core.ptrs q = s4.core.ptrs q := p5
  
  refine Runs.seq_le (TGSG_run s5 l BT (BT + 2 ^ l * l) (W + 8 * 2 ^ l) (W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m)
    (by rw [g5 601 (by decide)]; exact e601) (by rw [g5 650 (by decide)]; exact e650)
    (by rw [g5 633 (by decide)]; exact e633)
    (by rw [g5 634 (by decide)]; exact e634) (by rw [g5 673 (by decide)]; exact e673)
    (by rw [g5 678 (by decide)]; exact e678) (by rw [g5 10 (by decide)]; exact e10)
    (fun w hw i hi => by rw [i5]; exact i3b w hw i hi) le_rfl (Or.inl (by linarith))) (fun s6 h6 => ?_) le_rfl
  obtain ⟨o6, d6, p6, r6, i6a, i6b, m6a, m6b⟩ := h6
  have g6 : ∀ q, q ∉ CSp → q ∉ TGSGp → s6.core.ptrs q = s4.core.ptrs q := fun q h1 h2 => by rw [p6 q h2, g5 q h1]
  have bI6 : ∀ a, a < W → s6.intMem a = s.intMem a := fun a ha => by
    rw [i6a a (Or.inl (by linarith)), i5, bI4 a ha]
  have hTab6 : LindbladStructLearn.Mach.A1.Tab s6.intMem := by
    intro x y
    have hx : ((x : ℕ) : ℤ) < 4 := by exact_mod_cast x.isLt
    have hy : ((y : ℕ) : ℤ) < 4 := by exact_mod_cast y.isLt
    have hx0 : (0 : ℤ) ≤ ((x : ℕ) : ℤ) := by positivity
    have hy0 : (0 : ℤ) ≤ ((y : ℕ) : ℤ) := by positivity
    rw [bI6 _ (by linarith), bI6 _ (by linarith)]; exact hTab x y
  have hlt6 : ∀ t < l, ∀ u < nU, s6.intMem (W + nU + (t : ℤ) * nU + (u : ℤ)) = ltF s.intMem k qs U t u ∧
      0 ≤ s6.intMem (W + nU + (t : ℤ) * nU + (u : ℤ)) ∧ s6.intMem (W + nU + (t : ℤ) * nU + (u : ℤ)) ≤ 3 := by
    intro t ht u hu
    have h1 := lf_idx t u l nU ht hu
    have e : s6.intMem (W + nU + (t : ℤ) * nU + (u : ℤ)) = ltF s.intMem k qs U t u := by
      rw [i6a _ (Or.inl (by linarith)), i5, lt2 t ht u hu]
    rw [e]; exact ⟨rfl, hltR t ht u⟩
  
  refine Runs.seq_le (RBL_run s6 l nU (W + nU) (BT + 2 * (2 ^ l * l)) (BT + 2 * (2 ^ l * l) + 2 ^ l * nU)
    (by rw [g6 601 (by decide) (by decide)]; exact e601) (by rw [g6 605 (by decide) (by decide)]; exact e605)
    (by rw [g6 631 (by decide) (by decide)]; exact e631)
    (by rw [g6 635 (by decide) (by decide)]; exact e635)
    (by rw [g6 636 (by decide) (by decide)]; exact e636) (by rw [g6 10 (by decide) (by decide)]; exact e10)
    (by rw [g6 47 (by decide) (by decide)]; exact e47) hTab6
    (fun t ht x hx => (hlt6 t ht x hx).2)
    (by linarith) (by linarith) rfl) (fun s7 h7 => ?_) le_rfl
  obtain ⟨m7, r7, o7, d7, p7, i7a, i7b⟩ := h7
  have g7 : ∀ q, q ∉ CSp → q ∉ TGSGp → q ∉ RBp → s7.core.ptrs q = s4.core.ptrs q := fun q h1 h2 h3 => by
    rw [p7 q h3, g6 q h1 h2]
  have hlm6 : ∀ a b : ℤ, 0 ≤ a → a ≤ 3 → 0 ≤ b → b ≤ 3 → (fun a b => s6.intMem (4 + 4 * a + b)) a b = lmT s.intMem a b ∧
      0 ≤ (fun a b => s6.intMem (4 + 4 * a + b)) a b ∧ (fun a b => s6.intMem (4 + 4 * a + b)) a b ≤ 3 := by
    intro a b ha0 ha hb0 hb
    have := lf_tab_rng hTab a b ha0 ha hb0 hb
    simp only [lmT]; rw [bI6 _ (by linarith)]; exact ⟨rfl, this⟩
  have hph6 : ∀ a b : ℤ, 0 ≤ a → a ≤ 3 → 0 ≤ b → b ≤ 3 → (fun a b => s6.intMem (20 + 4 * a + b)) a b = phT s.intMem a b := by
    intro a b ha0 ha hb0 hb
    simp only [phT]; rw [bI6 _ (by linarith)]
  have hRv : ∀ v : ℕ, v < 2 ^ l → ∀ x : ℕ, x < nU → s7.intMem (BT + 2 * (2 ^ l * l) + (v : ℤ) * nU + x) =
      Rv (lmT s.intMem) (ltF s.intMem k qs U) v x := by
    intro v hv x hx
    rw [(i7b v hv).1 x hx]
    exact (lf_Rv_congr (fun a b => s6.intMem (4 + 4 * a + b)) (lmT s.intMem) (fun (t x : ℕ) => s6.intMem (W + nU + (t : ℤ) * nU + (x : ℤ))) (ltF s.intMem k qs U) l x hlm6 (fun t ht => hlt6 t ht x hx) v hv).1
  have hEv : ∀ v : ℕ, v < 2 ^ l → s7.intMem (BT + 2 * (2 ^ l * l) + 2 ^ l * nU + (v : ℤ)) =
      Ev (lmT s.intMem) (phT s.intMem) (ltF s.intMem k qs U) nU v := by
    intro v hv
    rw [(i7b v hv).2]
    exact lf_Ev_congr (fun a b => s6.intMem (4 + 4 * a + b)) (lmT s.intMem) (fun a b => s6.intMem (20 + 4 * a + b)) (phT s.intMem) (fun (t x : ℕ) => s6.intMem (W + nU + (t : ℤ) * nU + (x : ℤ))) (ltF s.intMem k qs U) l nU hlm6 hph6 hlt6 v hv
  
  refine Runs.seq_le (TTB_run s7 (2 ^ l) nU (BT + 2 * (2 ^ l * l)) (BT + 2 * (2 ^ l * l) + 2 ^ l * nU)
    (W + nU + l * nU) (W + 4 * 2 ^ l)
    (by rw [g7 650 (by decide) (by decide) (by decide), e650]; norm_num)
    (by rw [g7 605 (by decide) (by decide) (by decide)]; exact e605)
    (by rw [g7 635 (by decide) (by decide) (by decide)]; exact e635)
    (by rw [g7 636 (by decide) (by decide) (by decide)]; exact e636)
    (by rw [g7 632 (by decide) (by decide) (by decide)]; exact e632)
    (by rw [g7 672 (by decide) (by decide) (by decide)]; exact e672)
    (by rw [g7 10 (by decide) (by decide) (by decide)]; exact e10)
    (by rw [g7 11 (by decide) (by decide) (by decide)]; exact e11)
    (by rw [g7 45 (by decide) (by decide) (by decide)]; exact e45)
    (by rw [r7, r6 601 (by decide) (by decide), r5 601 (by decide)]; exact r601)
    (fun v hv x hx => by
      have hv' : v < 2 ^ l := hv
      rw [hRv v hv' x hx]
      exact (lf_Rv_congr _ _ _ _ l x (fun a b h1 h2 h3 h4 => ⟨rfl, (lf_tab_rng hTab a b h1 h2 h3 h4)⟩)
        (fun t ht => ⟨rfl, hltR t ht x⟩) v hv').2.1)) (fun s8 h8 => ?_) le_rfl
  obtain ⟨i8, o8, d8, p8, r8, m8a, m8b⟩ := h8
  push_cast at m8a m8b
  have g8 : ∀ q, q ∉ CSp → q ∉ TGSGp → q ∉ RBp → q ∉ TTp → s8.core.ptrs q = s4.core.ptrs q := fun q h1 h2 h3 h4 => by
    rw [p8 q h4, g7 q h1 h2 h3]
  have bI8 : ∀ a, a < W → s8.intMem a = s.intMem a := fun a ha => by
    have : a < BT + 2 * (2 ^ l * l) := by linarith
    rw [i8, i7a a (Or.inl this), bI6 a ha]
  have bM8 : ∀ a, a < W → s8.core.mem a = s.core.mem a := fun a ha => by
    rw [m8a a (Or.inl (by linarith)), m7, m6a a (Or.inl (by linarith)), m5a a (Or.inl (by linarith)), bM4 a ha]
  
  refine Runs.seq_le (CFB_run s8 k l LC (W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m + l * l) β
    (by rw [g8 600 (by decide) (by decide) (by decide) (by decide)]; exact e600)
    (by rw [g8 601 (by decide) (by decide) (by decide) (by decide)]; exact e601)
    (by rw [g8 679 (by decide) (by decide) (by decide) (by decide)]; exact e679)
    (by rw [g8 18 (by decide) (by decide) (by decide) (by decide)]; exact e18)
    (by rw [r8 600 (by decide) (by decide), r7, r6 600 (by decide) (by decide), r5 600 (by decide)]; exact r600)
    (by rw [r8 601 (by decide) (by decide), r7, r6 601 (by decide) (by decide), r5 601 (by decide)]; exact r601)
    (fun a ha => by
      have h1 := hmem _ (hqmem a ha)
      have ha' : (a : ℤ) < l := by exact_mod_cast ha
      rw [bI8 _ (by linarith), ← hqget a ha]; linarith)) (fun s9 h9 => ?_) le_rfl
  obtain ⟨i9, o9, d9, p9, r9, m9a, m9b⟩ := h9
  have g9 : ∀ q, q ∉ CSp → q ∉ TGSGp → q ∉ RBp → q ∉ TTp → q ∉ CFp → s9.core.ptrs q = s4.core.ptrs q :=
    fun q h1 h2 h3 h4 h5 => by rw [p9 q h5, g8 q h1 h2 h3 h4]
  
  refine (MOB_run s9 l m BT (BT + 2 ^ l * l) W (W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m + l * l) tauF
    (by rw [g9 601 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e601) (by rw [g9 650 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e650) (by rw [g9 502 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e502)
    (by rw [g9 633 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e633) (by rw [g9 634 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e634) (by rw [g9 10 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e10)
    (by rw [g9 670 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e670) (by rw [g9 671 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e671) (by rw [g9 672 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e672)
    (by rw [g9 673 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e673) (by rw [g9 674 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e674) (by rw [g9 675 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e675)
    (by rw [g9 676 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e676) (by rw [g9 677 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e677) (by rw [g9 679 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e679)
    (by linarith)
    (by rw [r9 601 (by decide) (by decide) (by decide) (by decide), r8 601 (by decide) (by decide), r7,
      r6 601 (by decide) (by decide), r5 601 (by decide)]; exact r601)
    (fun w hw i hi => by
      have hx := lf_idxP w i l hw hi
      rw [i9, i8, i7a _ (Or.inl (by linarith)), i6a _ (Or.inl (by linarith)), i5]; exact i3b w hw i hi)
    (fun w hw i hi => by
      have hx := lf_idxP w i l hw hi
      rw [i9, i8, i7a _ (Or.inl (by linarith)), i6b w hw i hi, (lf_tau hw hi).2]
      exact ⟨rfl, (lf_tau hw hi).1⟩)).mono (fun s10 h10 => ?_) le_rfl
  obtain ⟨i10, o10, d10, p10, r10, m10a, hval⟩ := h10
  have hSGt : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s9.core.mem (W + 8 * 2 ^ l + (w : ℤ) * l + i) = sgF (ltF s.intMem k qs U) nU l w i := by
    intro w hw i hi
    have hx := lf_idxP w i l hw hi
    have hx0 : (0 : ℤ) ≤ (w : ℤ) * l + i := by positivity
    rw [m9a _ (Or.inl (by linarith)), m8a _ (Or.inr (by linarith)), m7, m6b w hw i hi]
    unfold sgF
    apply lf_sgR
    intro j hj
    refine ⟨by rw [i5, i3b w hw j hj], ?_⟩
    rw [m5b i hi j hj]
    apply lf_csR
    intro x hx'
    have h1 := lf_idx i x l nU hi hx'
    have h2 := lf_idx j x l nU hj hx'
    exact ⟨by rw [lt2 i hi x hx'], by rw [lt2 j hj x hx']⟩
  have hRv : ∀ v : ℕ, v < 2 ^ l → ∀ x : ℕ, x < nU → s7.intMem (BT + 2 * (2 ^ l * l) + (v : ℤ) * nU + x) =
      Rv (lmT s.intMem) (ltF s.intMem k qs U) v x := by
    intro v hv x hx
    rw [(i7b v hv).1 x hx]
    exact (lf_Rv_congr (fun a b => s6.intMem (4 + 4 * a + b)) (lmT s.intMem) (fun (t x : ℕ) => s6.intMem (W + nU + (t : ℤ) * nU + (x : ℤ))) (ltF s.intMem k qs U) l x hlm6 (fun t ht => hlt6 t ht x hx) v hv).1
  have hEv : ∀ v : ℕ, v < 2 ^ l → s7.intMem (BT + 2 * (2 ^ l * l) + 2 ^ l * nU + (v : ℤ)) =
      Ev (lmT s.intMem) (phT s.intMem) (ltF s.intMem k qs U) nU v := by
    intro v hv
    rw [(i7b v hv).2]
    exact lf_Ev_congr (fun a b => s6.intMem (4 + 4 * a + b)) (lmT s.intMem) (fun a b => s6.intMem (20 + 4 * a + b)) (phT s.intMem) (fun (t x : ℕ) => s6.intMem (W + nU + (t : ℤ) * nU + (x : ℤ))) (ltF s.intMem k qs U) l nU hlm6 hph6 hlt6 v hv
  have hTP : ∀ v : ℕ, v < 2 ^ l → cAt s9.core.mem (W + 4 * 2 ^ l + 4 * (v : ℤ) + 2) =
      TPF s.intMem (ltF s.intMem k qs U) (rtF s.intMem k rA U) nU v := by
    intro v hv
    have hv' : (v : ℤ) < 2 ^ l := by exact_mod_cast hv
    rw [cAt_congr (m9a _ (Or.inl (by linarith))) (m9a _ (Or.inl (by linarith))), (m8b v hv).2]
    unfold TPF
    apply lf_ite
    · apply forall_congr'; intro x; apply imp_congr_right; intro hx
      have hx' : (x : ℤ) < nU := by exact_mod_cast hx
      rw [hRv v hv x hx, i7a _ (Or.inl (by linarith)), i6a _ (Or.inl (by linarith)), i5, rt2 x hx]
    · rw [hEv v hv]
  have hT1 : ∀ v : ℕ, v < 2 ^ l → cAt s9.core.mem (W + 4 * 2 ^ l + 4 * (v : ℤ)) = T1F s.intMem (ltF s.intMem k qs U) nU v := by
    intro v hv
    have hv' : (v : ℤ) < 2 ^ l := by exact_mod_cast hv
    rw [cAt_congr (m9a _ (Or.inl (by linarith))) (m9a _ (Or.inl (by linarith))), (m8b v hv).1]
    unfold T1F
    apply lf_ite
    · apply forall_congr'; intro x; apply imp_congr_right; intro hx
      rw [hRv v hv x hx]
    · rw [hEv v hv]
  have hcY : ∀ y, ∀ i < l, cyv s9.core.mem (W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m + l * l) y i =
      cY s.core.mem k β qs y i := by
    intro y i hi
    have hi' : (i : ℤ) < l := by exact_mod_cast hi
    unfold cyv cY
    split_ifs with hb
    · unfold cAt zF
      obtain ⟨e1, e2⟩ := m9b i hi
      have h1 := hmem _ (hqmem i hi)
      rw [e1, e2, bI8 _ (by linarith), ← hqget i hi, bM8 _ (by linarith), bM8 _ (by linarith)]
    · rfl
  have hτl : ∀ w < 2 ^ l, ∀ i < l, tauF w i < 2 ^ l := fun w hw i hi => (lf_tau hw hi).1
  refine ⟨by rw [o10, o9, o8, o7, o6, o5], by rw [d10, d9, d8, d7, d6, d5],
    fun q => ?_, fun q => ?_, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · intro h1 h2 h3 h4 h5 h6; rw [p10 q h6, g9 q h1 h2 h3 h4 h5]
  · intro hM b610 b611 b612 b613 b614 b620 b621
    rw [r10 q hM, r9 q b611 b612 b613 b614, r8 q b620 b621, r7, r6 q b611 b612, r5 q b610]
  · rcases ha with ha | ha
    · rw [i10, i9, i8, i7a a (Or.inl (by linarith)), i6a a (Or.inl (by linarith)), i5]
    · rw [i10, i9, i8, i7a a (Or.inr (by linarith)), i6a a (Or.inr (by linarith)), i5]
  · rcases ha with ha | ha
    · rw [m10a a (Or.inl ha), m9a a (Or.inl (by linarith)), m8a a (Or.inl (by linarith)), m7,
        m6a a (Or.inl (by linarith)), m5a a (Or.inl (by linarith))]
    · rw [← hLm] at ha
      rw [m10a a (Or.inr (by linarith)), m9a a (Or.inr (by linarith)), m8a a (Or.inr (by linarith)), m7,
        m6a a (Or.inr (by linarith)), m5a a (Or.inr (by linarith))]
  · rw [hval]
    unfold leafVal
    simp only []
    rw [hqs', hU, hnUe]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lf_ncG l (2 ^ l) _ _ _ _ tauF _ _ hτl (hcY y) hSGt hTP, lf_ncG l (2 ^ l) _ _ _ _ tauF _ _ hτl (hcY y) hSGt hT1]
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

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem _root_.solution :
    ∀ (s s4 : MState) (k l m nU : ℕ) (LC rA W BT : ℤ) (β : ℝ) (U qs : List ℤ)
    (hU : uniL s.intMem rA LC l = U) (hnUe : U.length = nU) (hqs' : qsL s.intMem LC l = qs)
    (hqget : ∀ a < l, qs[a]! = s.intMem (LC + a)) (hqmem : ∀ a < l, qs[a]! ∈ qs)
    (hmem : ∀ q ∈ qs, q + 3 * k + 2 < W)
    (hltR : ∀ t < l, ∀ x, 0 ≤ ltF s.intMem k qs U t x ∧ ltF s.intMem k qs U t x ≤ 3)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem) (hW : 36 ≤ W) (hLC : 0 ≤ LC ∧ LC + l ≤ W)
    (hBT : W + nU + (l + 1) * nU = BT)
    (e600 : s4.core.ptrs 600 = LC) (e601 : s4.core.ptrs 601 = l) (e605 : s4.core.ptrs 605 = nU)
    (e631 : s4.core.ptrs 631 = W + nU) (e632 : s4.core.ptrs 632 = W + nU + l * nU) (e633 : s4.core.ptrs 633 = BT)
    (e650 : s4.core.ptrs 650 = 2 ^ l) (e502 : s4.core.ptrs 502 = m) (e10 : s4.core.ptrs 10 = 0)
    (e11 : s4.core.ptrs 11 = 1) (e18 : s4.core.ptrs 18 = 3 * k + 3) (e45 : s4.core.ptrs 45 = 2)
    (e47 : s4.core.ptrs 47 = 4)
    (e634 : s4.core.ptrs 634 = BT + 2 ^ l * l) (e635 : s4.core.ptrs 635 = BT + 2 * (2 ^ l * l))
    (e636 : s4.core.ptrs 636 = BT + 2 * (2 ^ l * l) + 2 ^ l * nU)
    (e670 : s4.core.ptrs 670 = W) (e671 : s4.core.ptrs 671 = W + 2 * 2 ^ l) (e672 : s4.core.ptrs 672 = W + 4 * 2 ^ l)
    (e673 : s4.core.ptrs 673 = W + 8 * 2 ^ l) (e674 : s4.core.ptrs 674 = W + 8 * 2 ^ l + 2 ^ l * l)
    (e675 : s4.core.ptrs 675 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l)
    (e676 : s4.core.ptrs 676 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 2 * m)
    (e677 : s4.core.ptrs 677 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 4 * m)
    (e678 : s4.core.ptrs 678 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m)
    (e679 : s4.core.ptrs 679 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m + l * l)
    (r601 : s4.core.regs 601 = 0) (r600 : s4.core.regs 600 = β)
    (bI4 : ∀ a, a < W → s4.intMem a = s.intMem a)
    (lt2 : ∀ a < l, ∀ i < nU, s4.intMem (W + nU + a * nU + i) = ltF s.intMem k qs U a i)
    (rt2 : ∀ i < nU, s4.intMem (W + nU + l * nU + i) = rtF s.intMem k rA U i)
    (i3b : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s4.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (bM4 : ∀ a, a < W → s4.core.mem a = s.core.mem a),
    Runs (sq [CSB, TGSG, RBL, TTB, CFB, MOB]) s4 (fun u => u.output = s4.output ∧ u.durations = s4.durations ∧
      (∀ q, q ∉ CSp → q ∉ TGSGp → q ∉ RBp → q ∉ TTp → q ∉ CFp → q ∉ MOBp → u.core.ptrs q = s4.core.ptrs q) ∧
      (∀ q, q ∉ MOBr → q ≠ 610 → q ≠ 611 → q ≠ 612 → q ≠ 613 → q ≠ 614 → q ≠ 620 → q ≠ 621 →
        u.core.regs q = s4.core.regs q) ∧
      (∀ a, (a < BT + 2 ^ l * l ∨ BT + 2 * (2 ^ l * l) + 2 ^ l * nU + 2 ^ l ≤ a) → u.intMem a = s4.intMem a) ∧
      (∀ a, (a < W ∨ W + LEAFm l m ≤ a) → u.core.mem a = s4.core.mem a) ∧
      cpx (u.core.regs 602) (u.core.regs 603) = leafVal s.intMem s.core.mem k l m β rA LC)
      ((l * (l * (nU * 15 + 12) + 8) + 8) + ((2 ^ l * (l * (l * 10 + 30) + 10) + 6) +
        ((2 ^ l * (nU * 22 + 12) + l * 12 + nU * 5 + 20) + ((2 ^ l * (nU * 14 + 30) + 6) + ((l * 18 + 6) +
        (2 ^ l * (l * 16 + 40 + TMcost l (2 ^ l) m) + 6)))))) :=
  @LindbladStructLearn.Mach.B.LEAF_tail
end LindbladStructLearn.Mach.B
