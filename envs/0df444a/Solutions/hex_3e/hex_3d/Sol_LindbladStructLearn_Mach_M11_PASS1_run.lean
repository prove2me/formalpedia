-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.PASS1_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:15:05.33111+00:00
-- url     : https://prove2.me/submissions/6920608e-ff59-4272-9822-289078eee75f

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11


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
lemma Runs.ins_pred {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q (c - 1)) (hc : 1 ≤ c) : Runs (.seq (.ins i) b) s Q c :=
  (Runs.ins_seq hp h).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma sum_append {M : Type*} [AddCommMonoid M] (a b : ℕ) (F : (Fin (a + b) → Fin 2) → M) :
    ∑ c : Fin (a + b) → Fin 2, F c = ∑ c1 : Fin a → Fin 2, ∑ c2 : Fin b → Fin 2, F (Fin.append c1 c2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) (fun p => F (Fin.append p.1 p.2)) F (fun p => rfl)).symm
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
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.congr {p : ℤ} {Z : ℂ} {y1 y2 y1' y2' : MState} {L : List (ℕ × ℂ)} (h : WAcc k n p Z y1 y2 L)
    (e1 : y1'.core.mem = y1.core.mem) (e2 : y2'.core.mem = y2.core.mem) : WAcc k n p Z y1' y2' L :=
  ⟨fun j hj => by have := h.1 j hj; simp only [rdC, e1, e2] at this ⊢; exact this,
    fun a ha => by rw [e1, e2]; exact h.2 a ha⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma recA_gap (k : ℕ) (p : ℤ) {j j' : ℕ} (h : j < j') : recA k p j + (3 * k + 3) ≤ recA k p j' := by
  unfold recA
  have : ((j : ℤ) + 1) * (3 * k + 3) ≤ (j' : ℤ) * (3 * k + 3) := by
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  nlinarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma recA_geE (k : ℕ) (p : ℤ) (j : ℕ) : p + 1 ≤ recA k p j := by
  unfold recA; have : (0 : ℤ) ≤ j * (3 * k + 3) := by positivity
  omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma UCtx.congr {k n : ℕ} {p : ℤ} {t : ℝ} {s s' : MState} (h : UCtx k n p t s)
    (hp : ∀ q, (q < 400 ∨ q = 401 ∨ q = 402 ∨ q = 404 ∨ q = 405 ∨ q = 447) → s'.core.ptrs q = s.core.ptrs q)
    (hr1 : s'.core.regs 532 = s.core.regs 532) (hr2 : s'.core.regs 550 = s.core.regs 550)
    (hi : s'.intMem = s.intMem) : UCtx k n p t s' :=
  { p0 := (hp 0 (by norm_num)).trans h.p0, p10 := (hp 10 (by norm_num)).trans h.p10,
    p11 := (hp 11 (by norm_num)).trans h.p11, p12 := (hp 12 (by norm_num)).trans h.p12,
    p14 := (hp 14 (by norm_num)).trans h.p14, p18 := (hp 18 (by norm_num)).trans h.p18,
    p43 := (hp 43 (by norm_num)).trans h.p43, p45 := (hp 45 (by norm_num)).trans h.p45,
    p46 := (hp 46 (by norm_num)).trans h.p46, p47 := (hp 47 (by norm_num)).trans h.p47,
    p401 := (hp 401 (by norm_num)).trans h.p401, p402 := (hp 402 (by norm_num)).trans h.p402,
    p404 := (hp 404 (by norm_num)).trans h.p404, p405 := (hp 405 (by norm_num)).trans h.p405,
    p447 := (hp 447 (by norm_num)).trans h.p447, r532 := hr1.trans h.r532, r550 := hr2.trans h.r550,
    tab := hi ▸ h.tab, recs := hi ▸ h.recs, tabs := hi ▸ h.tabs, hp := h.hp }
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma P1BODY_fin (y : MState) :
    let u := P1BODY.fin y
    let b := y.core.ptrs 410
    let c := y.core.ptrs 410 - y.core.ptrs 402
    u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 410 → q ≠ 411 → q ≠ 413 → q ≠ 414 → q ≠ 416 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 410 = b + y.core.ptrs 18 ∧ u.core.ptrs 411 = y.core.ptrs 411 + 1 ∧
    (∀ q, (q < 420 ∨ 426 < q) → u.core.regs q = y.core.regs q) ∧
    u.core.mem = Function.update (Function.update (Function.update (Function.update y.core.mem
      c (y.core.regs 532 * y.core.mem (b + y.core.ptrs 18 - 1 - 1) + y.core.mem (b + 1)))
      (c + 1) (y.core.regs 532 * y.core.mem (b + y.core.ptrs 18 - 1 - 1 + 1) + y.core.mem (b + 1 + 1)))
      (c + 4) (y.core.regs 550)) (c + 5) (y.core.regs 550) := by
  intro u b c
  have e4 : ∀ x : ℤ, x + 1 + 1 + 1 + 1 = x + 4 := fun x => by ring
  have e5 : ∀ x : ℤ, x + 4 + 1 = x + 5 := fun x => by ring
  simp only [u, P1BODY, B.sq, Stmt2.fin, pad, pde, rld, pin, pcp, rmu, B.rad, psb, rst, ains_padd, ains_pdec,
    ains_load, ains_pinc, ains_pcopy, ains_mul, ains_add, ains_psub, ains_store]
  simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, if_true, if_false, ite_true, ite_false]
  refine ⟨trivial, trivial, trivial, fun q h1 h2 h3 h4 h5 => ?_, rfl, trivial, fun q hq => ?_, ?_⟩
  · simp only [h1, h2, h3, h4, h5, if_false]
  · have : q ≠ 420 ∧ q ≠ 421 ∧ q ≠ 422 ∧ q ≠ 423 ∧ q ≠ 425 ∧ q ≠ 426 := by omega
    simp only [this, if_false]
  · simp only [b, c, e4, e5]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma recA_ltK (k n : ℕ) (p : ℤ) {j : ℕ} (h : j < Kc k n) : recA k p j + (3 * k + 3) ≤ recA k p (Kc k n) :=
  recA_gap k p h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma P1BODY_noloop : P1BODY.NoLoop := by simp [P1BODY, B.sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma P1BODY_ms : P1BODY.msteps = 27 := by simp [P1BODY, B.sq, Stmt2.msteps]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
set_option maxHeartbeats 800000 in
theorem PASS1_run (k n : ℕ) (hk : 1 ≤ k) (p : ℤ) (t : ℝ) (s : MState) (hU : UCtx k n p t s) :
    Runs PASS1 s (fun u => UCtx k n p t u ∧ u.intMem = s.intMem ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q < 400, u.core.ptrs q = s.core.ptrs q) ∧
      (∀ q < 400, u.core.regs q = s.core.regs q) ∧
      (∀ j < Kc k n, u.core.mem (scC k n p j) = t * s.core.mem (recA k p j + 3 * k + 1) + s.core.mem (recA k p j + 1) ∧
        u.core.mem (scC k n p j + 1) = t * s.core.mem (recA k p j + 3 * k + 2) + s.core.mem (recA k p j + 2) ∧
        u.core.mem (scC k n p j + 4) = 0 ∧ u.core.mem (scC k n p j + 5) = 0) ∧
      (∀ w, (∀ j < Kc k n, w ≠ scC k n p j ∧ w ≠ scC k n p j + 1 ∧ w ≠ scC k n p j + 4 ∧ w ≠ scC k n p j + 5) →
        u.core.mem w = s.core.mem w)) (Kc k n * 29 + 4) := by
  have hp := hU.hp
  let Inv : ℕ → MState → Prop := fun jr s' =>
    UCtx k n p t s' ∧ s'.intMem = s.intMem ∧ s'.output = s.output ∧ s'.durations = s.durations ∧
    (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q) ∧
    s'.core.ptrs 410 = recA k p jr ∧ s'.core.ptrs 411 = jr ∧
    (∀ j < jr, s'.core.mem (scC k n p j) = t * s.core.mem (recA k p j + 3 * k + 1) + s.core.mem (recA k p j + 1) ∧
        s'.core.mem (scC k n p j + 1) = t * s.core.mem (recA k p j + 3 * k + 2) + s.core.mem (recA k p j + 2) ∧
        s'.core.mem (scC k n p j + 4) = 0 ∧ s'.core.mem (scC k n p j + 5) = 0) ∧
    (∀ w, (∀ j < jr, w ≠ scC k n p j ∧ w ≠ scC k n p j + 1 ∧ w ≠ scC k n p j + 4 ∧ w ≠ scC k n p j + 5) →
        s'.core.mem w = s.core.mem w)
  simp only [PASS1, B.sq, pcp, pin, ps]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 14) (y := 411) Inv (Kc k n) 27 (fun jr s' hs => ⟨hs.1.p14, hs.2.2.2.2.2.2.2.1⟩)
    (fun jr hjr s' hs => ?_) _ ?_).mono (fun u hu => ?_) (by omega)
  ·
    obtain ⟨sU, si, so, sd, sp, sr, s410, s411, sdone, sfr⟩ := hs
    refine Runs.of_fin P1BODY_noloop ?_ ((Stmt2.steps_le_msteps _ _).trans P1BODY_ms.le)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := P1BODY_fin (tick s')
    simp only [tick_ptrs, tick_regs, tick_mem, tick_intMem, tick_output, tick_durations] at c1 c2 c3 c4 c5 c6 c7 c8
    set u := P1BODY.fin (tick s') with hu
    have hA := recA_ltK k n p hjr
    have hA0 := recA_geE k p jr
    rw [s410, sU.p18, sU.p402, sU.r532, sU.r550] at c8
    rw [s410, sU.p18] at c5
    have hfr : ∀ z, (∀ j < jr, z ≠ scC k n p j ∧ z ≠ scC k n p j + 1 ∧ z ≠ scC k n p j + 4 ∧
        z ≠ scC k n p j + 5) → s'.core.mem z = s.core.mem z := sfr
    have rd : ∀ c : ℤ, 1 ≤ c → c ≤ 3 * k + 2 → s'.core.mem (recA k p jr + c) = s.core.mem (recA k p jr + c) := by
      intro c h1 h2
      refine hfr _ fun j hj => ?_
      have := recA_gap k p hj
      have := recA_ltK k n p (lt_trans hj hjr)
      unfold scC Dn; omega
    have r1 := rd 1 le_rfl (by omega)
    have r2 := rd 2 (by norm_num) (by omega)
    have r3 := rd (3 * k + 1) (by omega) (by omega)
    have r4 := rd (3 * k + 2) (by omega) (by omega)
    have e1 : recA k p jr + (3 * (k : ℤ) + 3) - 1 - 1 = recA k p jr + (3 * k + 1) := by ring
    have e2 : recA k p jr + (3 * (k : ℤ) + 1) + 1 = recA k p jr + (3 * k + 2) := by ring
    have e3 : recA k p jr + 1 + 1 = recA k p jr + 2 := by ring
    have e4 : recA k p jr - 2 * Dn k n p = scC k n p jr := rfl
    rw [e1, e2, e3, e4, r1, r2, r3, r4] at c8
    have d01 : scC k n p jr ≠ scC k n p jr + 1 := by omega
    have d04 : scC k n p jr ≠ scC k n p jr + 4 := by omega
    have d05 : scC k n p jr ≠ scC k n p jr + 5 := by omega
    have d14 : scC k n p jr + 1 ≠ scC k n p jr + 4 := by omega
    have d15 : scC k n p jr + 1 ≠ scC k n p jr + 5 := by omega
    have d45 : scC k n p jr + 4 ≠ scC k n p jr + 5 := by omega
    have v0 : u.core.mem (scC k n p jr) = t * s.core.mem (recA k p jr + 3 * k + 1) + s.core.mem (recA k p jr + 1) := by
      rw [c8, Function.update_of_ne d05, Function.update_of_ne d04, Function.update_of_ne d01,
        Function.update_self, add_assoc]
    have v1 : u.core.mem (scC k n p jr + 1) = t * s.core.mem (recA k p jr + 3 * k + 2) + s.core.mem (recA k p jr + 2) := by
      rw [c8, Function.update_of_ne d15, Function.update_of_ne d14, Function.update_self, add_assoc]
    have v4 : u.core.mem (scC k n p jr + 4) = 0 := by
      rw [c8, Function.update_of_ne d45, Function.update_self]
    have v5 : u.core.mem (scC k n p jr + 5) = 0 := by
      rw [c8, Function.update_self]
    have hupd : ∀ z, z ≠ scC k n p jr → z ≠ scC k n p jr + 1 → z ≠ scC k n p jr + 4 → z ≠ scC k n p jr + 5 →
        u.core.mem z = s'.core.mem z := by
      intro z h1 h2 h3 h4
      rw [c8, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
        Function.update_of_ne h1]
    refine ⟨sU.congr (fun q hq => by rw [tick_ptrs, c4 q (by omega) (by omega) (by omega) (by omega) (by omega)])
        (by rw [tick_regs, c7 _ (by norm_num)]) (by rw [tick_regs, c7 _ (by norm_num)]) (by rw [tick_intMem, c1]),
      by rw [tick_intMem, c1, si], by rw [tick_output, c2, so], by rw [tick_durations, c3, sd],
      fun q hq => by rw [tick_ptrs, c4 q (by omega) (by omega) (by omega) (by omega) (by omega), sp q hq],
      fun q hq => by rw [tick_regs, c7 q (by omega), sr q hq], ?_, ?_, fun j hj => ?_, fun z hz => ?_⟩
    · rw [tick_ptrs, c5]; unfold recA; push_cast; ring
    · rw [tick_ptrs, c6, s411]; push_cast; ring
    · rw [tick_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have hg : recA k p j + (3 * k + 3) ≤ recA k p jr := recA_gap k p hj
        have ne : ∀ i i' : ℤ, 0 ≤ i → i ≤ 5 → 0 ≤ i' → i' ≤ 5 → scC k n p j + i ≠ scC k n p jr + i' := by
          intro i i' a1 a2 a3 a4; unfold scC; omega
        obtain ⟨a1, a2, a3, a4⟩ := sdone j hj
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hupd _ (by simpa using ne 0 0 le_rfl (by norm_num) le_rfl (by norm_num))
            (by simpa using ne 0 1 le_rfl (by norm_num) (by norm_num) (by norm_num))
            (by simpa using ne 0 4 le_rfl (by norm_num) (by norm_num) (by norm_num))
            (by simpa using ne 0 5 le_rfl (by norm_num) (by norm_num) (by norm_num)), a1]
        · rw [hupd _ (by simpa using ne 1 0 (by norm_num) (by norm_num) le_rfl (by norm_num))
            (ne 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
            (ne 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
            (ne 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)), a2]
        · rw [hupd _ (by simpa using ne 4 0 (by norm_num) (by norm_num) le_rfl (by norm_num))
            (ne 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
            (ne 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
            (ne 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)), a3]
        · rw [hupd _ (by simpa using ne 5 0 (by norm_num) (by norm_num) le_rfl (by norm_num))
            (ne 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
            (ne 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
            (ne 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)), a4]
      · exact ⟨v0, v1, v4, v5⟩
    · rw [tick_mem]
      obtain ⟨z1, z2, z3, z4⟩ := hz jr (Nat.lt_succ_self _)
      rw [hupd z z1 z2 z3 z4]
      exact hfr z fun j hj => hz j (Nat.lt_succ_of_lt hj)
  ·
    refine ⟨hU.congr (fun q hq => ?_) rfl rfl rfl, rfl, rfl, rfl, fun q hq => ?_, fun q hq => rfl, ?_, ?_,
      fun j hj => absurd hj (Nat.not_lt_zero _), fun w _ => rfl⟩
    · simp only [ains_pset, ains_pinc, ains_pcopy, Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · simp only [ains_pset, ains_pinc, ains_pcopy, Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · simp [ains_pset, ains_pinc, ains_pcopy, Function.update_apply, hU.p12, recA]
    · simp [ains_pset, ains_pinc, ains_pcopy, Function.update_apply]
  · obtain ⟨sT, ⟨a1, a2, a3, a4, a5, a6, -, -, a9, a10⟩, rfl⟩ := hu
    exact ⟨a1.congr (fun _ _ => rfl) rfl rfl rfl, a2, a3, a4, a5, a6, a9, a10⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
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
open LindbladStructLearn.Rec
theorem _root_.solution :
    ∀ (k n : ℕ) (hk : 1 ≤ k) (p : ℤ) (t : ℝ) (s : MState) (hU : UCtx k n p t s),
    Runs PASS1 s (fun u => UCtx k n p t u ∧ u.intMem = s.intMem ∧ u.output = s.output ∧
      u.durations = s.durations ∧ (∀ q < 400, u.core.ptrs q = s.core.ptrs q) ∧
      (∀ q < 400, u.core.regs q = s.core.regs q) ∧
      (∀ j < Kc k n, u.core.mem (scC k n p j) = t * s.core.mem (recA k p j + 3 * k + 1) + s.core.mem (recA k p j + 1) ∧
        u.core.mem (scC k n p j + 1) = t * s.core.mem (recA k p j + 3 * k + 2) + s.core.mem (recA k p j + 2) ∧
        u.core.mem (scC k n p j + 4) = 0 ∧ u.core.mem (scC k n p j + 5) = 0) ∧
      (∀ w, (∀ j < Kc k n, w ≠ scC k n p j ∧ w ≠ scC k n p j + 1 ∧ w ≠ scC k n p j + 4 ∧ w ≠ scC k n p j + 5) →
        u.core.mem w = s.core.mem w)) (Kc k n * 29 + 4) :=
  @LindbladStructLearn.Mach.M11.PASS1_run
end LindbladStructLearn.Mach.M11
