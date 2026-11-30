-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.EPP_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:48:51.411825+00:00
-- url     : https://prove2.me/submissions/f652fc55-95ef-4fd6-a340-fd666ff73e5c

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
import Theorems.hex_4e.hex_16.Thm_LindbladStructLearn_Mach_M11_RESTR_run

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
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + r) < n := by
  have := hD (1 + r) (by omega)
  rwa [rad, if_neg (by omega), if_pos (by omega)] at this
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
lemma Runs.ite_t {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : s.core.ptrs x ≤ s.core.ptrs y) (ha : Runs a (tick s) Q c) : Runs (.ite x y a b) s Q (c + 1) := by
  obtain ⟨s1, m, he, hm, hq⟩ := ha
  exact ⟨s1, m + 1, Exec2.iteT hc he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ite_f {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : ¬ s.core.ptrs x ≤ s.core.ptrs y) (hb : Runs b (tick s) (fun s' => Q (tick s')) c) :
    Runs (.ite x y a b) s Q (c + 2) := by
  obtain ⟨s1, m, he, hm, hq⟩ := hb
  exact ⟨tick s1, m + 2, Exec2.iteF hc he, by omega, hq⟩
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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq_pred {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R (c - c1)) (hc : c1 ≤ c) : Runs (.seq a b) s R c :=
  (Runs.seq ha hb).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.last {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ} (h : Q (ains i s))
    (hc : 1 ≤ c) : Runs (.ins i) s Q c := (Runs.ins hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma tab_ph (im : ℤ → ℤ) (h : Tab im) (x y : Fin 4) :
    im (20 + 4 * (x : ℤ) + (y : ℤ)) = (phexp x y : ℤ) := by
  have := (h x y).2; push_cast at this; exact this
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
lemma p_lt_recA (p : ℤ) (j : ℕ) : p < recA k p j := by
  unfold recA; have : (0 : ℤ) ≤ j * (3 * k + 3) := by positivity
  omega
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
lemma l6 (k : ℕ) : (s6 k).length = INIT13.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
variable {n k : ℕ}
lemma letter_lt {D : ℕ → ℕ} (hD : InRange k n D) (i : ℕ) (h1 : k + 1 ≤ i) (h2 : i ≤ 3 * k) : D i < 4 := by
  have := hD i h2; simp only [Rec.rad, show i ≠ 0 by omega, if_false, show ¬ i ≤ k by omega] at this; exact this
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m5 : t5.length = 2 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
lemma toL_val {z : ℤ} (h0 : 0 ≤ z) (h3 : z ≤ 3) : ((toL z : ℕ) : ℤ) = z := by
  simp only [toL]; rw [Nat.mod_eq_of_lt (by omega)]; omega
end LindbladStructLearn.Gibbs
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma tab_lm (im : ℤ → ℤ) (hT : Mach.A1.Tab im) : ∀ x y : ℤ, 0 ≤ x → x ≤ 3 → 0 ≤ y → y ≤ 3 →
    Mach.B.lmT im x y = ((letterMul (toL x) (toL y) : ℕ) : ℤ) ∧
      Mach.B.phT im x y = (LindbladStructLearn.Mach.A1.phexp (toL x) (toL y) : ℤ) := by
  intro x y hx0 hx3 hy0 hy3
  have := hT (toL x) (toL y)
  rw [toL_val hx0 hx3, toL_val hy0 hy3] at this
  exact this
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
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_mem {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} : r ∈ keepL D keep ↔ r < D 0 ∧ keep r = true := by
  simp [keepL]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_len_le (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL
  exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_pw (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_get_lt (D : ℕ → ℕ) (keep : ℕ → Bool) (r : ℕ) (h : r < (keepL D keep).length) :
    (keepL D keep)[r] < D 0 :=
  (keepL_mem.1 (List.getElem_mem h)).1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_get_keep (D : ℕ → ℕ) (keep : ℕ → Bool) (r : ℕ) (h : r < (keepL D keep).length) :
    keep ((keepL D keep)[r]) = true :=
  (keepL_mem.1 (List.getElem_mem h)).2
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_get_mono (D : ℕ → ℕ) (keep : ℕ → Bool) {r r' : ℕ} (hr : r < r')
    (h : r' < (keepL D keep).length) : (keepL D keep)[r] < (keepL D keep)[r'] :=
  List.pairwise_iff_getElem.1 (keepL_pw D keep) r r' (by omega) h hr
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_zero (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) :
    compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_site (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + r) =
      if h : r < (keepL D keep).length then D (1 + (keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_pos (by omega)]
  have e : 1 + r - 1 = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_l1 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + k + r) =
      if h : r < (keepL D keep).length then f1 ((keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have e : 1 + k + r - 1 - k = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_l2 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + 2 * k + r) =
      if h : r < (keepL D keep).length then f2 ((keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have e : 1 + 2 * k + r - 1 - 2 * k = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma rad_zero' : rad k n 0 = k + 1 := by simp [rad]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma rad_site' (r : ℕ) (hr : r < k) : rad k n (1 + r) = n := by
  unfold rad; rw [if_neg (by omega), if_pos (by omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma rad_l1' (r : ℕ) (hr : r < k) : rad k n (1 + k + r) = 4 := by
  unfold rad; rw [if_neg (by omega), if_neg (by omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma rad_l2' (r : ℕ) (hr : r < k) : rad k n (1 + 2 * k + r) = 4 := by
  unfold rad; rw [if_neg (by omega), if_neg (by omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
theorem compD_ok (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D) (keep : ℕ → Bool)
    (f1 f2 : ℕ → ℕ) (hf1 : ∀ r < D 0, f1 r < 4) (hf2 : ∀ r < D 0, f2 r < 4)
    (hnz : ∀ r < D 0, keep r = true → ¬ (f1 r = 0 ∧ f2 r = 0)) :
    InRange k n (compD k D keep f1 f2) ∧ validD k (compD k D keep f1 f2) := by
  have hs := s_le hD
  have hlen := keepL_len_le D keep
  constructor
  · intro i hi
    rcases pos_cases (k := k) i hi with h | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · subst h; rw [compD_zero, rad_zero']; omega
    · rw [compD_site D keep f1 f2 r hr, rad_site' r hr]
      split_ifs with h
      · exact site_lt hD _ (by have := keepL_get_lt D keep r h; omega)
      · omega
    · rw [compD_l1 D keep f1 f2 r hr, rad_l1' r hr]
      split_ifs with h
      · exact hf1 _ (keepL_get_lt D keep r h)
      · omega
    · rw [compD_l2 D keep f1 f2 r hr, rad_l2' r hr]
      split_ifs with h
      · exact hf2 _ (keepL_get_lt D keep r h)
      · omega
  · intro r hr
    rw [compD_zero]
    refine ⟨fun h => ?_, fun h => ⟨?_, fun h1 => ?_⟩⟩
    · rw [compD_site D keep f1 f2 r hr, compD_l1 D keep f1 f2 r hr, compD_l2 D keep f1 f2 r hr]
      simp only [dif_neg (show ¬ r < (keepL D keep).length by omega), and_self]
    · rw [compD_l1 D keep f1 f2 r hr, compD_l2 D keep f1 f2 r hr, dif_pos h, dif_pos h]
      exact hnz _ (keepL_get_lt D keep r h) (keepL_get_keep D keep r h)
    · rw [compD_site D keep f1 f2 r hr, compD_site D keep f1 f2 (r + 1) (by omega),
        dif_pos h, dif_pos h1]
      exact site_strict hv hs (keepL_get_mono D keep (Nat.lt_succ_self r) h1) (keepL_get_lt D keep _ h1)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
theorem compD_pair_kept (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D) (keep : ℕ → Bool)
    (f1 f2 : ℕ → ℕ) (hf1 : ∀ r < D 0, f1 r < 4) (hf2 : ∀ r < D 0, f2 r < 4)
    (hnz : ∀ r < D 0, keep r = true → ¬ (f1 r = 0 ∧ f2 r = 0)) (r : ℕ) (hr : r < D 0) (hk : keep r = true)
    (i : Fin n) (hi : (i : ℕ) = D (1 + r)) :
    (pairOf n k (compD k D keep f1 f2)).1 i = ⟨f1 r % 4, Nat.mod_lt _ (by norm_num)⟩ ∧
    (pairOf n k (compD k D keep f1 f2)).2 i = ⟨f2 r % 4, Nat.mod_lt _ (by norm_num)⟩ := by
  have hs := s_le hD
  obtain ⟨hD', hv'⟩ := compD_ok hn hD hv keep f1 f2 hf1 hf2 hnz
  have hmem : r ∈ keepL D keep := keepL_mem.2 ⟨hr, hk⟩
  obtain ⟨r', hr', he⟩ := List.mem_iff_getElem.1 hmem
  have hr'k : r' < k := by have := keepL_len_le D keep; omega
  have hsite : (i : ℕ) = compD k D keep f1 f2 (1 + r') := by
    rw [compD_site D keep f1 f2 r' hr'k, dif_pos hr', he]; exact hi
  have h := pairOf_site hD' hv' r' (by rw [compD_zero]; exact hr') i hsite
  rw [h.1, h.2]
  constructor
  · apply Fin.ext; simp only [L1]; rw [compD_l1 D keep f1 f2 r' hr'k, dif_pos hr', he]
  · apply Fin.ext; simp only [L2]; rw [compD_l2 D keep f1 f2 r' hr'k, dif_pos hr', he]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_true (R : ℕ → ℕ) : keepL R (fun _ => true) = List.range (R 0) := by simp [keepL]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma letterMul_zero_l (x : Fin 4) : letterMul 0 x = x := by fin_cases x <;> rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma lmN_lt (a b : ℕ) : lmN a b < 4 := (letterMul (f4 a) (f4 b)).isLt
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma lmN_zero_l (b : ℕ) : lmN 0 b = b % 4 := by
  unfold lmN
  have : f4 0 = 0 := rfl
  rw [this, letterMul_zero_l]; rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma tpD_eq {R : ℕ → ℕ} (hR : InRange k n R) (hv : validD k R) (c : ℕ) :
    tpD k R c = compD k R (fun _ => true) (fun r => c / 4 ^ r % 4)
      (fun r => lmN (c / 4 ^ r % 4) (R (1 + 2 * k + r))) := by
  have hs := s_le hR
  funext i
  by_cases h0 : i = 0
  · subst h0; rw [compD_zero, keepL_true]; simp [tpD]
  by_cases h1 : i ≤ k
  · obtain ⟨r, hr, rfl⟩ : ∃ r < k, i = 1 + r := ⟨i - 1, by omega, by omega⟩
    rw [compD_site _ _ _ _ r hr]
    simp only [keepL_true, List.length_range, List.getElem_range]
    simp only [tpD]; rw [if_neg (by omega), if_pos (by omega)]
    split_ifs with h
    · rfl
    · exact ((hv r hr).1 (by omega)).1
  by_cases h2 : i ≤ 2 * k
  · obtain ⟨r, hr, rfl⟩ : ∃ r < k, i = 1 + k + r := ⟨i - 1 - k, by omega, by omega⟩
    rw [compD_l1 _ _ _ _ r hr]
    simp only [keepL_true, List.length_range, List.getElem_range]
    simp only [tpD]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have e : 1 + k + r - 1 - k = r := by omega
    simp only [e]
    split_ifs <;> rfl
  by_cases h3 : i ≤ 3 * k
  · obtain ⟨r, hr, rfl⟩ : ∃ r < k, i = 1 + 2 * k + r := ⟨i - 1 - 2 * k, by omega, by omega⟩
    rw [compD_l2 _ _ _ _ r hr]
    simp only [keepL_true, List.length_range, List.getElem_range]
    simp only [tpD]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have e : 1 + 2 * k + r - 1 - 2 * k = r := by omega
    simp only [e]
    split_ifs <;> rfl
  · simp only [tpD, compD]
    rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tp_hyps :
    (∀ c, ∀ r < R 0, c / 4 ^ r % 4 < 4) ∧ (∀ c, ∀ r < R 0, lmN (c / 4 ^ r % 4) (R (1 + 2 * k + r)) < 4) ∧
    (∀ c, ∀ r < R 0, (fun _ => true) r = true →
      ¬ (c / 4 ^ r % 4 = 0 ∧ lmN (c / 4 ^ r % 4) (R (1 + 2 * k + r)) = 0)) := by
  have hs := s_le hR
  refine ⟨fun c r _ => Nat.mod_lt _ (by norm_num), fun c r _ => lmN_lt _ _, ?_⟩
  intro c r hr _ ⟨h1, h2⟩
  rw [h1, lmN_zero_l, Nat.mod_eq_of_lt (l2_lt hR r (by omega))] at h2
  have hl1 : R (1 + k + r) = 0 := by
    have hlt := site_lt hR r (by omega)
    have := (pairOf_site hR hv r hr ⟨R (1 + r), hlt⟩ rfl).1
    rw [hz] at this
    have h := congrArg Fin.val this
    simp only [L1, Pi.zero_apply, Fin.val_zero] at h
    rw [Nat.mod_eq_of_lt (l1_lt hR r (by omega))] at h
    exact h.symm
  exact ((hv r (by omega)).2 hr).1 ⟨hl1, h2⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
lemma tpD_site (c r : ℕ) (hr : r < R 0) (i : Fin n) (hi : (i : ℕ) = R (1 + r)) :
    (pairOf n k (tpD k R c)).1 i = f4 (c / 4 ^ r % 4) ∧
    (pairOf n k (tpD k R c)).2 i = f4 (lmN (c / 4 ^ r % 4) (R (1 + 2 * k + r))) := by
  obtain ⟨a, b, d⟩ := tp_hyps hn hR hv hz
  rw [tpD_eq hR hv]
  exact compD_pair_kept hn hR hv _ _ _ (a c) (b c) (d c) r hr rfl i hi
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma mem_keepL {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} : r ∈ keepL D keep ↔ r < D 0 ∧ keep r = true := by
  simp [keepL]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_length_le (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_get (D : ℕ → ℕ) (keep : ℕ → Bool) (r' : ℕ) (h : r' < (keepL D keep).length) :
    (keepL D keep)[r'] < D 0 ∧ keep (keepL D keep)[r'] = true :=
  mem_keepL.1 (List.getElem_mem h)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_zeroG : compD k D keep f1 f2 0 = (keepL D keep).length := by
  simp [compD]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_siteG (r' : ℕ) (hr : r' < k) :
    compD k D keep f1 f2 (1 + r') =
      if h : r' < (keepL D keep).length then D (1 + (keepL D keep)[r']) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + r' - 1 = r' by omega]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l1G (r' : ℕ) (hr : r' < k) :
    compD k D keep f1 f2 (1 + k + r') =
      if h : r' < (keepL D keep).length then f1 (keepL D keep)[r'] else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + k + r' - 1 - k = r' by omega]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l2G (r' : ℕ) (hr : r' < k) :
    compD k D keep f1 f2 (1 + 2 * k + r') =
      if h : r' < (keepL D keep).length then f2 (keepL D keep)[r'] else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + 2 * k + r' - 1 - 2 * k = r' by omega]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
variable {D keep f1 f2}
lemma compD_inRangeG (hn : 1 ≤ n) (hD : InRange k n D) (hf1 : ∀ r < D 0, f1 r < 4)
    (hf2 : ∀ r < D 0, f2 r < 4) : InRange k n (compD k D keep f1 f2) := by
  have hs := s_le hD
  have hL := keepL_length_le D keep
  intro i hi
  rcases pos_cases (k := k) i hi with h | ⟨r', hr, rfl⟩ | ⟨r', hr, rfl⟩ | ⟨r', hr, rfl⟩
  · subst h; rw [compD_zeroG]; simp [rad]; omega
  · rw [compD_siteG D keep f1 f2 r' hr, rad, if_neg (by omega), if_pos (by omega)]
    split_ifs with h
    · exact site_lt hD _ (by have := (keepL_get D keep r' h).1; omega)
    · omega
  · rw [compD_l1G D keep f1 f2 r' hr, rad, if_neg (by omega), if_neg (by omega)]
    split_ifs with h
    · exact hf1 _ (keepL_get D keep r' h).1
    · omega
  · rw [compD_l2G D keep f1 f2 r' hr, rad, if_neg (by omega), if_neg (by omega)]
    split_ifs with h
    · exact hf2 _ (keepL_get D keep r' h).1
    · omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma restrD_hyps :
    (∀ r < D 0, D (1 + k + r) < 4) ∧ (∀ r < D 0, D (1 + 2 * k + r) < 4) ∧
    ∀ (keep : ℕ → Bool), ∀ r < D 0, keep r = true → ¬ (D (1 + k + r) = 0 ∧ D (1 + 2 * k + r) = 0) := by
  have hs := s_le hD
  exact ⟨fun r hr => l1_lt hD r (by omega), fun r hr => l2_lt hD r (by omega),
    fun _ r hr _ => ((hv r (by omega)).2 hr).1⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
lemma restrD_inRange (hn : 1 ≤ n) (u : ℕ) : InRange k n (restrD k D u) :=
  compD_inRangeG hn hD (restrD_hyps hD hv).1 (restrD_hyps hD hv).2.1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma Runs.toEx {st : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ} (h : Runs st s Q c) :
    ∃ s' m, Exec2 st s s' m ∧ m ≤ c ∧ Q s' := h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
theorem CLR_run (k z : ℕ) (s : MState) (h10 : s.core.ptrs 10 = 0) (h46 : s.core.ptrs 46 = k) :
    ∃ s' m, Exec2 (CLR k z) s s' m ∧ m ≤ 5 * k + 10 ∧ (∀ r ≤ k, s'.intMem (zb k z - r) = 0) ∧
      (∀ w, (∀ r ≤ k, w ≠ zb k z - r) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, q ≠ 450 → q ≠ 451 → s'.core.ptrs q = s.core.ptrs q := by
  classical
  let Inv : ℕ → MState → Prop := fun j t =>
    t.core.ptrs 450 = zb k z - j ∧ t.core.ptrs 451 = j ∧
    (∀ q, q ≠ 450 → q ≠ 451 → t.core.ptrs q = s.core.ptrs q) ∧ t.core.mem = s.core.mem ∧
    t.core.regs = s.core.regs ∧
    (∀ w, t.intMem w = if ∃ r < j, w = zb k z - r then 0 else s.intMem w)
  refine Runs.toEx ?_
  simp only [CLR, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.seq_pred (Runs.forLoop (x := 46) (y := 451) Inv k 3 (fun j t ht => ⟨?_, ht.2.1⟩)
    (fun j hj t ht => ?_) _ ?_) (fun u hu => ?_) (by norm_num; omega)
  · rw [ht.2.2.1 46 (by norm_num) (by norm_num), h46]
  · obtain ⟨t450, t451, tp, tm, tr, ti⟩ := ht
    refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [B.sq, Stmt2.steps])
    have t10 : t.core.ptrs 10 = 0 := (tp 10 (by norm_num) (by norm_num)).trans h10
    simp only [B.sq, Stmt2.fin, ist, pde, pin, ains_istore, ains_pdec, ains_pinc, tick_eq]
    refine ⟨?_, ?_, fun q h1 h2 => ?_, tm, tr, fun w => ?_⟩
    · simp [Function.update_apply, t450]; ring
    · simp [Function.update_apply, t451]
    · simp [Function.update_apply, h1, h2, tp q h1 h2]
    · simp only [Function.update_apply, t450, t10]
      by_cases hw : w = zb k z - j
      · rw [if_pos hw, if_pos ⟨j, by omega, hw⟩]
      · rw [if_neg hw, ti w]
        by_cases hx : ∃ r < j, w = zb k z - r
        · rw [if_pos hx, if_pos (by obtain ⟨r, hr, e⟩ := hx; exact ⟨r, by omega, e⟩)]
        · rw [if_neg hx, if_neg]
          rintro ⟨r, hr, e⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | h
          · exact hx ⟨r, h, e⟩
          · exact hw (by rw [e, h])
  · refine ⟨by simp, by simp, fun q h1 h2 => by simp [h1, h2], rfl, rfl, fun w => by simp⟩
  · obtain ⟨sT, ⟨t450, t451, tp, tm, tr, ti⟩, rfl⟩ := hu
    refine Runs.last (by trivial) ?_ (by omega)
    have t10 : sT.core.ptrs 10 = 0 := (tp 10 (by norm_num) (by norm_num)).trans h10
    simp only [ist, ains_istore, tick_eq]
    refine ⟨fun r hr => ?_, fun w hw => ?_, tm, tr, fun q h1 h2 => tp q h1 h2⟩
    · simp only [Function.update_apply, t450, t10]
      rcases Nat.lt_or_ge r k with h | h
      · have : zb k z - (r : ℤ) ≠ zb k z - k := by omega
        rw [if_neg this, ti, if_pos ⟨r, h, rfl⟩]
      · have : r = k := by omega
        subst this; simp
    · simp only [Function.update_apply, t450]
      rw [if_neg (hw k le_rfl), ti, if_neg]
      rintro ⟨r, hr, e⟩; exact hw r hr.le e
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
theorem POW2_run (s : MState) (e : ℕ) (h431 : s.core.ptrs 431 = e) :
    ∃ s' m, Exec2 POW2 s s' m ∧ m ≤ 4 * e + 4 ∧ s'.core.ptrs 432 = 2 ^ e ∧
      s'.intMem = s.intMem ∧ s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, q ≠ 432 → q ≠ 536 → s'.core.ptrs q = s.core.ptrs q := by
  classical
  let Inv : ℕ → MState → Prop := fun j t =>
    t.core.ptrs 432 = 2 ^ j ∧ t.core.ptrs 536 = j ∧
    (∀ q, q ≠ 432 → q ≠ 536 → t.core.ptrs q = s.core.ptrs q) ∧ t.core.mem = s.core.mem ∧
    t.core.regs = s.core.regs ∧ t.intMem = s.intMem
  refine Runs.toEx ?_
  simp only [POW2, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 431) (y := 536) Inv e 2 (fun j t ht => ⟨?_, ht.2.1⟩)
    (fun j hj t ht => ?_) _ ?_).mono (fun u hu => ?_) (by omega)
  · rw [ht.2.2.1 431 (by norm_num) (by norm_num), h431]
  · obtain ⟨t1, t2, tp, tm, tr, ti⟩ := ht
    refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [B.sq, Stmt2.steps])
    simp only [B.sq, Stmt2.fin, pad, pin, ains_padd, ains_pinc, tick_eq, Function.update_apply]
    refine ⟨?_, ?_, fun q h1 h2 => ?_, tm, tr, ti⟩
    · simp [t1, pow_succ]; ring
    · simp [t2]
    · simp [h1, h2, tp q h1 h2]
  · refine ⟨by simp, by simp, fun q h1 h2 => by simp [h1, h2], rfl, rfl, rfl⟩
  · obtain ⟨sT, ⟨t1, t2, tp, tm, tr, ti⟩, rfl⟩ := hu
    exact ⟨t1, ti, tm, tr, tp⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma dig_zero (B x : ℕ) : dig B x 0 = x % B := by simp [dig]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma dig_succ (B x r : ℕ) : dig B x (r + 1) = dig B (x / B) r := by
  unfold dig; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma dig_inc (B : ℕ) (hB : 2 ≤ B) : ∀ (m x : ℕ), (∀ r < m, dig B x r = B - 1) → dig B x m < B - 1 →
    ∀ r, dig B (x + 1) r = if r < m then 0 else if r = m then dig B x m + 1 else dig B x r := by
  intro m
  induction m with
  | zero =>
    intro x _ hm r
    rw [dig_zero] at hm
    have hBp : 0 < B := by omega
    have e : x + 1 = B * (x / B) + (x % B + 1) := by have := Nat.div_add_mod x B; omega
    have hx : (x + 1) / B = x / B := by
      rw [e, Nat.add_comm, Nat.add_mul_div_left _ _ hBp, Nat.div_eq_of_lt (by omega), zero_add]
    rcases r with _ | r
    · simp only [lt_irrefl, if_false, if_true, dig_zero]
      rw [e, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · simp only [Nat.not_lt_zero, if_false, show r + 1 ≠ 0 by omega, dig_succ, hx]
  | succ m ih =>
    intro x hr hm r
    have h0 := hr 0 (by omega)
    rw [dig_zero] at h0
    have hx : (x + 1) / B = x / B + 1 := by
      have := Nat.div_add_mod x B
      have e : x + 1 = B * (x / B + 1) := by rw [h0] at this; zify [show 1 ≤ B by omega] at this ⊢; linarith
      rw [e, Nat.mul_div_cancel_left _ (by omega)]
    have hr' : ∀ r < m, dig B (x / B) r = B - 1 := fun r h => by rw [← dig_succ]; exact hr _ (by omega)
    have hm' : dig B (x / B) m < B - 1 := by rw [← dig_succ]; exact hm
    rcases r with _ | r
    · simp only [show 0 < m + 1 by omega, if_true, dig_zero]
      have := Nat.div_add_mod x B
      have e : x + 1 = B * (x / B + 1) := by rw [h0] at this; zify [show 1 ≤ B by omega] at this ⊢; linarith
      rw [e]; simp
    · rw [dig_succ, hx, ih (x / B) hr' hm' r, dig_succ, dig_succ]
      simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma mod_all (B : ℕ) (hB : 1 ≤ B) : ∀ (n x : ℕ), (∀ r < n, dig B x r = B - 1) → x % B ^ n = B ^ n - 1 := by
  intro n
  induction n with
  | zero => intro x _; simp [Nat.mod_one]
  | succ n ih =>
    intro x h
    have h0 := h 0 (by omega); rw [dig_zero] at h0
    have h1 := ih (x / B) (fun r hr => by rw [← dig_succ]; exact h _ (by omega))
    rw [pow_succ, mul_comm, Nat.mod_mul, h0, h1]
    have : 1 ≤ B ^ n := Nat.one_le_pow _ _ hB
    zify [hB, this, Nat.one_le_pow (n+1) B hB, show 1 ≤ B * B ^ n from Nat.one_le_iff_ne_zero.2 (by positivity)]
    ring
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma exists_low (B : ℕ) (hB : 2 ≤ B) (k x : ℕ) (hx : x + 1 < B ^ (k + 1)) :
    ∃ m ≤ k, (∀ r < m, dig B x r = B - 1) ∧ dig B x m < B - 1 := by
  classical
  have hex : ∃ m, dig B x m < B - 1 ∧ m ≤ k := by
    by_contra hc
    push Not at hc
    have hall : ∀ r < k + 1, dig B x r = B - 1 := fun r hr => by
      have := hc r; have h2 : dig B x r < B := Nat.mod_lt _ (by omega)
      have := this; by_contra hne
      exact absurd (hc r) (by intro h; have := h; omega)
    have := mod_all B (by omega) (k + 1) x hall
    have hle := Nat.mod_le x (B ^ (k + 1))
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).2, fun r hr => ?_, (Nat.find_spec hex).1⟩
  have hn := Nat.find_min hex hr
  have h2 : dig B x r < B := Nat.mod_lt _ (by omega)
  have hrk : r ≤ k := by have := (Nat.find_spec hex).2; omega
  by_contra hne
  exact hn ⟨by omega, hrk⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem carry_run (k z : ℕ) (Bs : ℕ) (hB : 2 ≤ Bs) (lim : ℕ) (hlim : (lim : ℤ) = Bs - 2)
    (s : MState) (stop : Stmt2) (hstopE : ∀ t : MState,
      (∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → t.core.ptrs q = s.core.ptrs q) → 0 ≤ t.core.ptrs 452 →
      t.core.ptrs 452 ≤ (lim : ℤ) →
      Runs stop t (fun u => u.core.ptrs 450 = 0 ∧ u.core.ptrs 451 = t.core.ptrs 451 ∧
        u.intMem = Function.update t.intMem (t.core.ptrs 451) (t.core.ptrs 452 + 1) ∧
        u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
        ∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → u.core.ptrs q = t.core.ptrs q) 3)
    (X : ℕ) (hX450 : X ≠ 450) (hX451 : X ≠ 451) (hX452 : X ≠ 452)
    (h10 : s.core.ptrs 10 = 0) (hX : s.core.ptrs X = lim) (c : ℕ)
    (hc : c + 1 < Bs ^ (k + 1)) (hb : ∀ r ≤ k, s.intMem (zb k z - r) = (dig Bs c r : ℤ)) :
    ∃ s' m, Exec2 (sq [ps 450 1, ps 451 (zb k z),
        .loop 450 10 (sq [ild 452 451, .ite 452 X stop (sq [ist 451 10, pde 451])])]) s s' m ∧
      m ≤ 10 * k + 20 ∧ (∀ r ≤ k, s'.intMem (zb k z - r) = (dig Bs (c + 1) r : ℤ)) ∧
      (∀ w, (∀ r ≤ k, w ≠ zb k z - r) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → s'.core.ptrs q = s.core.ptrs q := by
  classical
  obtain ⟨m, hmk, hlow, hm⟩ := exists_low Bs hB k c hc
  have hinc := dig_inc Bs hB m c hlow hm
  let Inv : ℕ → MState → Prop := fun j t =>
    (∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → t.core.ptrs q = s.core.ptrs q) ∧ t.core.mem = s.core.mem ∧
    t.core.regs = s.core.regs ∧
    (j ≤ m → t.core.ptrs 450 = 1 ∧ t.core.ptrs 451 = zb k z - j ∧
      ∀ w, t.intMem w = if ∃ r < j, w = zb k z - r then 0 else s.intMem w) ∧
    (j = m + 1 → t.core.ptrs 450 = 0 ∧ ∀ w, t.intMem w =
      if w = zb k z - m then ((dig Bs c m + 1 : ℕ) : ℤ) else if ∃ r < m, w = zb k z - r then 0 else s.intMem w)
  refine Runs.toEx ?_
  simp only [B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.loop (x := 450) (y := 10) Inv (m + 1) 6 (fun j hj t ht => ⟨?_, ?_⟩) (fun t ht => ?_) _ ?_).mono
    (fun u hu => ?_) (by have : (m + 1) * (6 + 2) + 1 ≤ 8 * k + 9 := by nlinarith
                         omega)
  · obtain ⟨tp, -, -, hA, -⟩ := ht
    rw [(hA (by omega)).1, tp 10 (by norm_num) (by norm_num) (by norm_num), h10]; norm_num
  · obtain ⟨tp, tm, tr, hA, -⟩ := ht
    obtain ⟨t450, t451, ti⟩ := hA (by omega)
    have tX : t.core.ptrs X = lim := by rw [tp X hX450 hX451 hX452, hX]
    have t10 : t.core.ptrs 10 = 0 := by rw [tp 10 (by norm_num) (by norm_num) (by norm_num), h10]
    have hdj : t.intMem (zb k z - j) = (dig Bs c j : ℤ) := by
      rw [ti, if_neg (by rintro ⟨r, hr, e⟩; omega), hb j (by omega)]
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    set t1 := ains (.integerLoad 452 451) (tick t) with ht1
    have t1p : ∀ q, q ≠ 452 → t1.core.ptrs q = t.core.ptrs q := fun q hq => by
      simp [ht1, Function.update_apply, hq]
    have t1452 : t1.core.ptrs 452 = (dig Bs c j : ℤ) := by simp [ht1, t451, hdj]
    have t1i : t1.intMem = t.intMem := rfl
    have t1m : t1.core.mem = t.core.mem := rfl
    have t1r : t1.core.regs = t.core.regs := rfl
    rcases Nat.lt_or_ge j m with hjm | hjm
    ·
      have hd : dig Bs c j = Bs - 1 := hlow j hjm
      refine (Runs.ite_f (c := 3) ?_ ?_).mono (fun u hu => hu) (by omega)
      · rw [t1452, t1p X hX452, tX, hlim, hd]; push_cast [show 1 ≤ Bs by omega]; omega
      · refine Runs.ins_pred (by trivial) ?_ (by omega)
        refine Runs.last (by trivial) ?_ (by omega)
        simp only [ains_istore, ains_pdec, tick_eq]
        refine ⟨fun q h1 h2 h3 => ?_, tm, tr, fun _ => ⟨?_, ?_, fun w => ?_⟩, fun h => absurd h (by omega)⟩
        · simp [Function.update_apply, h1, h2, h3, t1p q h3, tp q h1 h2 h3]
        · simp [Function.update_apply, t1p 450 (by norm_num), t450]
        · simp [Function.update_apply, t1p 451 (by norm_num), t451]; ring
        · simp only [Function.update_apply, t1p 451 (by norm_num), t451, t1p 10 (by norm_num), t10, t1i]
          by_cases hw : w = zb k z - j
          · rw [if_pos hw, if_pos ⟨j, by omega, hw⟩]
          · rw [if_neg hw, ti w]
            by_cases hx : ∃ r < j, w = zb k z - r
            · rw [if_pos hx, if_pos (by obtain ⟨r, hr, e⟩ := hx; exact ⟨r, by omega, e⟩)]
            · rw [if_neg hx, if_neg]
              rintro ⟨r, hr, e⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | h
              · exact hx ⟨r, h, e⟩
              · exact hw (by rw [e, h])
    ·
      have hjm' : j = m := by omega
      subst hjm'
      refine (Runs.ite_t (c := 3) ?_ ?_).mono (fun u hu => hu) (by omega)
      · rw [t1452, t1p X hX452, tX, hlim]; push_cast [show 1 ≤ Bs by omega] at hm ⊢; omega
      · refine (hstopE (tick t1) (fun q h1 h2 h3 => (t1p q h3).trans (tp q h1 h2 h3))
          (by show 0 ≤ t1.core.ptrs 452; rw [t1452]; positivity) (by
          show t1.core.ptrs 452 ≤ (lim : ℤ)
          rw [t1452, hlim]; push_cast [show 1 ≤ Bs by omega] at hm ⊢; omega)).mono (fun u hu => ?_) le_rfl
        obtain ⟨u450, u451, ui, um, ur, up⟩ := hu
        refine ⟨fun q h1 h2 h3 => ?_, by rw [tick_mem, um]; exact tm, by rw [tick_regs, ur]; exact tr,
          fun h => absurd h (by omega), fun _ => ⟨by rw [tick_ptrs, u450], fun w => ?_⟩⟩
        · rw [tick_ptrs, up q h1 h2 h3]; exact (t1p q h3).trans (tp q h1 h2 h3)
        · rw [tick_intMem, ui]
          show Function.update t1.intMem (t1.core.ptrs 451) (t1.core.ptrs 452 + 1) w = _
          rw [t1p 451 (by norm_num), t451, t1452, t1i, Function.update_apply]
          by_cases hw : w = zb k z - j
          · rw [if_pos hw, if_pos hw]; push_cast; ring
          · rw [if_neg hw, if_neg hw, ti]
  · obtain ⟨tp, -, -, -, hB'⟩ := ht
    rw [(hB' rfl).1, tp 10 (by norm_num) (by norm_num) (by norm_num), h10]
  · refine ⟨fun q h1 h2 h3 => by simp [Function.update_apply, h1, h2, h3], rfl, rfl,
      fun _ => ⟨by simp, by simp, fun w => by simp⟩, fun h => absurd h (by omega)⟩
  · obtain ⟨sT, ⟨tp, tm, tr, -, hB'⟩, rfl⟩ := hu
    obtain ⟨-, ti⟩ := hB' rfl
    refine ⟨fun r hr => ?_, fun w hw => ?_, tm, tr, fun q h1 h2 h3 => tp q h1 h2 h3⟩
    · rw [tick_intMem, ti, hinc r]
      rcases lt_trichotomy r m with h | h | h
      · rw [if_neg (by omega), if_pos ⟨r, h, rfl⟩, if_pos h]; rfl
      · subst h; simp
      · rw [if_neg (by omega), if_neg (by rintro ⟨r', hr', e⟩; omega), if_neg (by omega),
          if_neg (by omega), hb r hr]
    · rw [tick_intMem, ti, if_neg (hw m hmk), if_neg]
      rintro ⟨r, hr, e⟩; exact hw r (by omega) e
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem INC_run (k z : ℕ) (s : MState) (h10 : s.core.ptrs 10 = 0) (h11 : s.core.ptrs 11 = 1) (u : ℕ)
    (hu : u + 1 < 2 ^ (k + 1)) (hb : ∀ r ≤ k, s.intMem (zb k z - r) = bit u r) :
    ∃ s' m, Exec2 (INC k z) s s' m ∧ m ≤ 10 * k + 20 ∧ (∀ r ≤ k, s'.intMem (zb k z - r) = bit (u + 1) r) ∧
      (∀ w, (∀ r ≤ k, w ≠ zb k z - r) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → s'.core.ptrs q = s.core.ptrs q := by
  have := carry_run k z 2 le_rfl 0 (by norm_num) s (sq [ist 451 11, ps 450 0]) (fun t tp h0 hl => by
      have t11 : t.core.ptrs 11 = 1 := by rw [tp 11 (by norm_num) (by norm_num) (by norm_num), h11]
      have e : t.core.ptrs 452 = 0 := by push_cast at hl; omega
      simp only [B.sq]
      refine Runs.ins_pred (by trivial) ?_ (by omega)
      refine Runs.last (by trivial) ?_ (by omega)
      simp only [ist, ps, ains_istore, ains_pset]
      refine ⟨by simp, by simp [Function.update_apply], ?_, by simp, by simp, fun q h1 h2 h3 => by
        simp [Function.update_apply, h1]⟩
      simp [e, t11])
    10 (by norm_num) (by norm_num) (by norm_num) h10 (by rw [h10]; rfl) u hu (fun r hr => hb r hr)
  exact this
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem INC4_run (k z : ℕ) (s : MState) (h10 : s.core.ptrs 10 = 0) (h45 : s.core.ptrs 45 = 2) (c : ℕ)
    (hc : c + 1 < 4 ^ (k + 1)) (hb : ∀ r ≤ k, s.intMem (zb k z - r) = c / 4 ^ r % 4) :
    ∃ s' m, Exec2 (INC4 k z) s s' m ∧ m ≤ 10 * k + 20 ∧
      (∀ r ≤ k, s'.intMem (zb k z - r) = (c + 1) / 4 ^ r % 4) ∧
      (∀ w, (∀ r ≤ k, w ≠ zb k z - r) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, q ≠ 450 → q ≠ 451 → q ≠ 452 → s'.core.ptrs q = s.core.ptrs q := by
  have hdig : ∀ x r : ℕ, ((dig 4 x r : ℕ) : ℤ) = (x : ℤ) / 4 ^ r % 4 := fun x r => by
    unfold dig; push_cast; rfl
  obtain ⟨s', m, he, hm, h1, h2, h3, h4, h5⟩ := carry_run k z 4 (by norm_num) 2 (by norm_num) s
    (sq [pin 452, ist 451 452, ps 450 0]) (fun t _ _ _ => by
      simp only [B.sq]
      refine Runs.ins_pred (by trivial) ?_ (by omega)
      refine Runs.ins_pred (by trivial) ?_ (by omega)
      refine Runs.last (by trivial) ?_ (by omega)
      simp only [ist, ps, pin, ains_istore, ains_pset, ains_pinc]
      refine ⟨by simp, by simp [Function.update_apply], by simp [Function.update_apply], by simp, by simp,
        fun q h1 h2 h3 => by simp [Function.update_apply, h1, h3]⟩)
    45 (by norm_num) (by norm_num) (by norm_num) h10 (by rw [h45]; rfl) c hc
    (fun r hr => by rw [hb r hr, hdig])
  refine ⟨s', m, he, hm, fun r hr => ?_, h2, h3, h4, h5⟩
  rw [h1 r hr, hdig]; push_cast; rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma oval_sum (k n : ℕ) : ∀ (q : ℕ) (D : ℕ → ℕ),
    ∑ i ∈ Finset.range (q + 1), D i * ∏ i' ∈ Finset.Ioc i q, Rec.rad k n i' = Rec.oval k n q D
  | 0, D => by simp [Rec.oval]
  | q + 1, D => by
      rw [Finset.sum_range_succ, Rec.oval, ← oval_sum k n q D, Finset.sum_mul]
      simp only [Finset.Ioc_self, Finset.prod_empty, mul_one]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.prod_Ioc_succ_top (by simp at hi; omega), mul_assoc]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma wt_sum (k n : ℕ) (D : ℕ → ℕ) :
    ∑ i ∈ Finset.range (3 * k + 1), D i * wt k n i * (3 * k + 3) = oN k n D * (3 * k + 3) := by
  rw [← Finset.sum_mul]; unfold oN wt; rw [← oval_sum]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
theorem LOOK_run (k n z : ℕ) (hn : 1 ≤ n) (hz : z ≤ 4) (s : MState) (p : ℤ) (h12 : s.core.ptrs 12 = p)
    (h405 : s.core.ptrs 405 = n + k + 6) (h447 : s.core.ptrs 447 = 3 * k + 1) (htabs : TabsOK k n s.intMem)
    (D : ℕ → ℕ) (hD : InRange k n D) (hDV : ∀ i ≤ 3 * k, s.intMem (zb k z - i) = D i) :
    ∃ s' m, Exec2 (LOOK k z) s s' m ∧ m ≤ 30 * k + 20 ∧ s'.core.ptrs 440 = recA k p (oN k n D) ∧
      s'.intMem = s.intMem ∧ s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, (q < 440 ∨ 446 < q) → s'.core.ptrs q = s.core.ptrs q := by
  classical
  let S : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, D i * wt k n i * (3 * k + 3)
  let Inv : ℕ → MState → Prop := fun j t =>
    t.core.ptrs 440 = p + 1 + (S j : ℤ) ∧ t.core.ptrs 441 = zb k 5 - (j : ℤ) * ((n : ℤ) + k + 6) ∧
    t.core.ptrs 442 = zb k z - j ∧ t.core.ptrs 446 = j ∧
    (∀ q, (q < 440 ∨ 446 < q) → t.core.ptrs q = s.core.ptrs q) ∧ t.intMem = s.intMem ∧
    t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs
  refine Runs.toEx ?_
  simp only [LOOK, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 447) (y := 446) Inv (3 * k + 1) 7 (fun j t ht => ⟨?_, ht.2.2.2.1⟩)
    (fun j hj t ht => ?_) _ ?_).mono (fun u hu => ?_) (by norm_num; omega)
  · rw [ht.2.2.2.2.1 447 (by norm_num), h447]; push_cast; ring
  · obtain ⟨t440, t441, t442, t446, tp, ti, tm, tr⟩ := ht
    have hj' : j ≤ 3 * k := by omega
    have hDj : t.intMem (t.core.ptrs 442) = D j := by rw [ti, t442, hDV j hj']
    have hT : t.intMem (t.core.ptrs 441 - (D j : ℤ)) = ((D j * wt k n j * (3 * k + 3) : ℕ) : ℤ) := by
      rw [ti, t441, htabs j hj' (D j) (hD j hj').le]
    have t405 : t.core.ptrs 405 = n + k + 6 := by rw [tp 405 (by norm_num), h405]
    refine Runs.of_fin (by simp [lookBody, B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [lookBody, B.sq, Stmt2.steps])
    simp only [lookBody, B.sq, Stmt2.fin, ild, psb, pad, pde, pin, ains_iload, ains_psub, ains_padd,
      ains_pdec, ains_pinc, tick_eq]
    refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, ti, tm, tr⟩
    · simp only [Function.update_apply]; simp only [if_true, if_false, show (444:ℕ) ≠ 443 by norm_num,
        show (445:ℕ) ≠ 443 by norm_num, show (445:ℕ) ≠ 444 by norm_num, show (440:ℕ) ≠ 443 by norm_num,
        show (440:ℕ) ≠ 444 by norm_num, show (440:ℕ) ≠ 445 by norm_num, show (440:ℕ) ≠ 441 by norm_num,
        show (440:ℕ) ≠ 442 by norm_num, show (440:ℕ) ≠ 446 by norm_num, show (444:ℕ) ≠ 441 by norm_num, show (441:ℕ) ≠ 443 by norm_num,
        hDj, t440]
      rw [hT]; simp only [S, Finset.sum_range_succ]; push_cast; ring
    · simp [Function.update_apply, t441, t405]; ring
    · simp [Function.update_apply, t442]; ring
    · simp [Function.update_apply, t446]
    · have : q ≠ 440 ∧ q ≠ 441 ∧ q ≠ 442 ∧ q ≠ 443 ∧ q ≠ 444 ∧ q ≠ 445 ∧ q ≠ 446 := by omega
      simp [Function.update_apply, this, tp q hq]
  · refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, rfl, rfl, rfl⟩
    · simp [S, h12]
    · simp
    · simp
    · simp
    · have : q ≠ 440 ∧ q ≠ 441 ∧ q ≠ 442 ∧ q ≠ 446 := by omega
      simp [Function.update_apply, this]
  · obtain ⟨sT, ⟨t440, -, -, -, tp, ti, tm, tr⟩, rfl⟩ := hu
    refine ⟨?_, ti, tm, tr, fun q hq => by rw [tick_ptrs, tp q hq]⟩
    rw [tick_ptrs, t440]
    simp only [S, recA]; rw [wt_sum]; push_cast; ring
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_len_le (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_mem_lt {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} (h : r ∈ keepL D keep) : r < D 0 := by
  unfold keepL at h; simp only [List.mem_filter, List.mem_range] at h; exact h.1
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_getD_lt (D : ℕ → ℕ) (keep : ℕ → Bool) (r : ℕ) (hr : r < (keepL D keep).length) :
    (keepL D keep).getD r 0 < D 0 := by
  apply keepL_mem_lt (keep := keep)
  rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_zero : compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_site (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + r) =
    if r < (keepL D keep).length then D (1 + (keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_pos (by omega), show 1 + r - 1 = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l1 (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + k + r) =
    if r < (keepL D keep).length then f1 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 1 + k + r - 1 - k = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l2 (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + 2 * k + r) =
    if r < (keepL D keep).length then f2 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 1 + 2 * k + r - 1 - 2 * k = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_inRange (n : ℕ) (hn : 1 ≤ n) (h0 : D 0 ≤ k) (hs : ∀ r < D 0, D (1 + r) < n)
    (h1 : ∀ r < D 0, f1 r < 4) (h2 : ∀ r < D 0, f2 r < 4) : InRange k n (compD k D keep f1 f2) := by
  intro i hi
  have hL := keepL_len_le D keep
  rcases pos_cases (k := k) i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [compD_zero]; simp only [Rec.rad, if_pos]; omega
  · rw [compD_site k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + r) = n := by simp only [Rec.rad]; rw [if_neg (by omega), if_pos (by omega)]
    rw [this]; split_ifs with h
    · exact hs _ (keepL_getD_lt D keep r h)
    · omega
  · rw [compD_l1 k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; split_ifs with h
    · exact h1 _ (keepL_getD_lt D keep r h)
    · omega
  · rw [compD_l2 k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + 2 * k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; split_ifs with h
    · exact h2 _ (keepL_getD_lt D keep r h)
    · omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_s {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) : D 0 ≤ k := by
  have := hD 0 (by omega); simp only [Rec.rad, if_pos] at this; omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_site {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + r) < n := by
  have := hD (1 + r) (by omega); simp only [Rec.rad] at this; rwa [if_neg (by omega), if_pos (by omega)] at this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_l1 {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + k + r) < 4 := by
  have := hD (1 + k + r) (by omega); simp only [Rec.rad] at this; rwa [if_neg (by omega), if_neg (by omega)] at this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma inRange_l2 {k n : ℕ} {D : ℕ → ℕ} (hD : InRange k n D) (r : ℕ) (hr : r < k) :
    D (1 + 2 * k + r) < 4 := by
  have := hD (1 + 2 * k + r) (by omega); simp only [Rec.rad] at this
  rwa [if_neg (by omega), if_neg (by omega)] at this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma restrD_inRange (k n : ℕ) (hn : 1 ≤ n) (D : ℕ → ℕ) (hD : InRange k n D) (u : ℕ) :
    InRange k n (restrD k D u) := by
  have hs := inRange_s hD
  exact compD_inRange k D _ _ _ n hn hs (fun r hr => inRange_site hD r (by omega))
    (fun r hr => inRange_l1 hD r (by omega)) (fun r hr => inRange_l2 hD r (by omega))
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma lmN_lt (a b : ℕ) : lmN a b < 4 := (letterMul (f4 a) (f4 b)).isLt
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (R : ℕ → ℕ) (c : ℕ)
lemma tpD_zero : tpD k R c 0 = R 0 := by simp [tpD]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (R : ℕ → ℕ) (c : ℕ)
lemma tpD_site (r : ℕ) (hr : r < k) : tpD k R c (1 + r) = R (1 + r) := by
  simp only [tpD]; rw [if_neg (by omega), if_pos (by omega)]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (R : ℕ → ℕ) (c : ℕ)
lemma tpD_l1 (r : ℕ) (hr : r < k) : tpD k R c (1 + k + r) = if r < R 0 then c / 4 ^ r % 4 else 0 := by
  simp only [tpD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 1 + k + r - 1 - k = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (R : ℕ → ℕ) (c : ℕ)
lemma tpD_l2 (r : ℕ) (hr : r < k) : tpD k R c (1 + 2 * k + r) =
    if r < R 0 then lmN (c / 4 ^ r % 4) (R (1 + 2 * k + r)) else 0 := by
  simp only [tpD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 1 + 2 * k + r - 1 - 2 * k = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (R : ℕ → ℕ) (c : ℕ)
lemma tpD_inRange (n : ℕ) (hR : InRange k n R) : InRange k n (tpD k R c) := by
  intro i hi
  rcases pos_cases (k := k) i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [tpD_zero]; exact hR 0 (by omega)
  · rw [tpD_site k R c r hr]; exact hR _ hi
  · rw [tpD_l1 k R c r hr]
    have : Rec.rad k n (1 + k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; split_ifs
    · exact Nat.mod_lt _ (by norm_num)
    · omega
  · rw [tpD_l2 k R c r hr]
    have : Rec.rad k n (1 + 2 * k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; split_ifs
    · exact lmN_lt _ _
    · omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma zb_cell_inZones (k z i : ℕ) (hz : z ≤ 4) (hi : i ≤ 4 * k + 7) : InZones k (zb k z - i) := by
  unfold InZones zb
  constructor
  · have : (z : ℤ) ≤ 4 := by exact_mod_cast hz
    have : (z : ℤ) * (4 * k + 8) ≤ 4 * (4 * k + 8) := by nlinarith
    push_cast; omega
  · have : (0 : ℤ) ≤ (z : ℤ) * (4 * k + 8) := by positivity
    omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma zb_cell_ne (k z z' i i' : ℕ) (hz : z ≠ z') (hi : i ≤ 4 * k + 7) (hi' : i' ≤ 4 * k + 7) :
    zb k z - i ≠ zb k z' - i' := by
  unfold zb; intro h
  rcases Nat.lt_or_gt_of_ne hz with h1 | h1
  · have : (z : ℤ) + 1 ≤ z' := by exact_mod_cast h1
    have : ((z : ℤ) + 1) * (4 * k + 8) ≤ (z' : ℤ) * (4 * k + 8) := by nlinarith
    push_cast at h; nlinarith
  · have : (z' : ℤ) + 1 ≤ z := by exact_mod_cast h1
    have : ((z' : ℤ) + 1) * (4 * k + 8) ≤ (z : ℤ) * (4 * k + 8) := by nlinarith
    push_cast at h; nlinarith
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma Dn_pos (k n : ℕ) (p : ℤ) (hp : 36 ≤ p) : p + 100 < Dn k n p := by
  unfold Dn; have := p_lt_recA (k := k) p (Kc k n); omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma notMb_of_gt (k n : ℕ) (p : ℤ) (w : ℤ) (h : -3 * Dn k n p + 7 < w) : NotMb k n p w := by
  intro u _ i hi e; subst e; unfold mbC at h
  have : (0 : ℤ) ≤ 8 * (u : ℤ) := by positivity
  have : (i : ℤ) < 8 := by exact_mod_cast hi
  omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma notMb_sc (k n : ℕ) (p : ℤ) (hp : 36 ≤ p) (j : ℕ) (i : ℤ) (hi : 0 ≤ i) :
    NotMb k n p (scC k n p j + i) := by
  apply notMb_of_gt; unfold scC
  have := p_lt_recA (k := k) p j; have := Dn_pos k n p hp; omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma notMb_rec (k n : ℕ) (p : ℤ) (hp : 36 ≤ p) (j : ℕ) (i : ℤ) (hi : 0 ≤ i) :
    NotMb k n p (recA k p j + i) := by
  apply notMb_of_gt
  have := p_lt_recA (k := k) p j; have := Dn_pos k n p hp; omega
end LindbladStructLearn.Mach.M11.PB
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
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma UCtx.of_EF {k n : ℕ} {p : ℤ} {t : ℝ} {s0 s : MState} (hU : UCtx k n p t s0) (h : EF k n p s0 s) :
    UCtx k n p t s := by
  have P : ∀ q, Kp q → s.core.ptrs q = s0.core.ptrs q := h.ptrs
  have hI : ∀ w : ℤ, 0 ≤ w → s.intMem w = s0.intMem w := fun w hw =>
    h.int w (fun hz => by unfold InZones at hz; omega)
  have Pq : ∀ q, Kp q → s.core.ptrs q = s0.core.ptrs q := P
  refine ⟨by rw [Pq 0 (by unfold Kp; omega)]; exact hU.p0, by rw [Pq 10 (by unfold Kp; omega)]; exact hU.p10,
    by rw [Pq 11 (by unfold Kp; omega)]; exact hU.p11, by rw [Pq 12 (by unfold Kp; omega)]; exact hU.p12,
    by rw [Pq 14 (by unfold Kp; omega)]; exact hU.p14, by rw [Pq 18 (by unfold Kp; omega)]; exact hU.p18,
    by rw [Pq 43 (by unfold Kp; omega)]; exact hU.p43, by rw [Pq 45 (by unfold Kp; omega)]; exact hU.p45,
    by rw [Pq 46 (by unfold Kp; omega)]; exact hU.p46, by rw [Pq 47 (by unfold Kp; omega)]; exact hU.p47,
    by rw [Pq 401 (by unfold Kp; omega)]; exact hU.p401, by rw [Pq 402 (by unfold Kp; omega)]; exact hU.p402,
    by rw [Pq 404 (by unfold Kp; omega)]; exact hU.p404, by rw [Pq 405 (by unfold Kp; omega)]; exact hU.p405,
    by rw [Pq 447 (by unfold Kp; omega)]; exact hU.p447,
    by rw [h.regs 532 (by unfold Kr; omega)]; exact hU.r532, by rw [h.regs 550 (by unfold Kr; omega)]; exact hU.r550,
    ?_, ?_, ?_, hU.hp⟩
  · intro x y
    rw [hI _ (by positivity), hI _ (by positivity)]; exact hU.tab x y
  · intro j hj i hi
    rw [hI _ (by have := p_lt_recA (k := k) p j; have := hU.hp; omega)]; exact hU.recs j hj i hi
  · intro i hi v hv
    rw [h.int _ (fun hz => by
      unfold InZones at hz
      have : (0 : ℤ) ≤ (i : ℤ) * ((n : ℤ) + k + 6) := by positivity
      omega)]
    exact hU.tabs i hi v hv
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tpStep_eq (y : MState) : tpStep.fin y =
    (sq tpPost).fin ((Stmt2.ite 476 43 skp (psb 476 476 47)).fin ((sq tpPre).fin y)) := rfl
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tpPre_fin (y : MState) (site al pr lm ph : ℤ)
    (h1 : y.intMem (y.core.ptrs 478) = site) (h2 : y.intMem (y.core.ptrs 480) = al)
    (h3 : y.intMem (y.core.ptrs 479) = pr)
    (h4 : y.intMem (al + al + (al + al) + pr + y.core.ptrs 47) = lm)
    (h5 : y.intMem (al + al + (al + al) + pr + 20) = ph)
    (d1 : y.core.ptrs 480 ≠ y.core.ptrs 481) (d2 : y.core.ptrs 479 ≠ y.core.ptrs 481)
    (d3 : y.core.ptrs 479 ≠ y.core.ptrs 482)
    (d4 : al + al + (al + al) + pr + y.core.ptrs 47 ≠ y.core.ptrs 481)
    (d5 : al + al + (al + al) + pr + y.core.ptrs 47 ≠ y.core.ptrs 482)
    (d6 : al + al + (al + al) + pr + 20 ≠ y.core.ptrs 481)
    (d7 : al + al + (al + al) + pr + 20 ≠ y.core.ptrs 482)
    (d8 : al + al + (al + al) + pr + 20 ≠ y.core.ptrs 483) :
    let u := (sq tpPre).fin y
    u.intMem = Function.update (Function.update (Function.update y.intMem (y.core.ptrs 481) site)
      (y.core.ptrs 482) al) (y.core.ptrs 483) lm ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧
    (∀ q, q < 476 ∨ 491 < q → u.core.ptrs q = y.core.ptrs q) ∧
    (∀ q, 476 < q → q < 485 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 476 = y.core.ptrs 476 + ph := by
  intro u
  simp only [u, tpPre, B.sq, Stmt2.fin, ps, pcp, pin, pde, pad, psb, ild, ist, ains_pset, ains_pcopy, ains_pinc,
    ains_pdec, ains_padd, ains_psub, ains_iload, ains_istore]
  simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, ite_true, ite_false, h1, h2, h3, d1, d2, d3,
    h4, h5, d4, d5, d6, d7, d8]
  refine ⟨trivial, trivial, trivial, fun q hq => ?_, fun q hq hq' => ?_, ?_⟩
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · simp
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tpIte_fin (z : MState) :
    let u := (Stmt2.ite 476 43 skp (psb 476 476 47)).fin z
    u.intMem = z.intMem ∧ u.core.mem = z.core.mem ∧ u.core.regs = z.core.regs ∧
    (∀ q, q ≠ 476 → u.core.ptrs q = z.core.ptrs q) ∧
    u.core.ptrs 476 = (if z.core.ptrs 476 ≤ z.core.ptrs 43 then z.core.ptrs 476
      else z.core.ptrs 476 - z.core.ptrs 47) := by
  intro u
  simp only [u, Stmt2.fin]
  by_cases h : z.core.ptrs 476 ≤ z.core.ptrs 43
  · simp only [h, if_true, skp, pcp, Stmt2.fin, ains_pcopy, tick_eq, Function.update_eq_self]
    exact ⟨trivial, trivial, trivial, fun _ _ => trivial, trivial⟩
  · simp only [h, if_false, psb, Stmt2.fin, ains_psub, tick_eq, Function.update_apply]
    refine ⟨trivial, trivial, trivial, fun q hq => ?_, ?_⟩
    · rw [if_neg hq]
    · rw [if_pos trivial]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tpPost_fin (w : MState) :
    let u := (sq tpPost).fin w
    u.intMem = w.intMem ∧ u.core.mem = w.core.mem ∧ u.core.regs = w.core.regs ∧
    (∀ q, (q < 478 ∨ 484 < q) → u.core.ptrs q = w.core.ptrs q) ∧
    u.core.ptrs 478 = w.core.ptrs 478 - 1 ∧ u.core.ptrs 479 = w.core.ptrs 479 - 1 ∧
    u.core.ptrs 480 = w.core.ptrs 480 - 1 ∧ u.core.ptrs 481 = w.core.ptrs 481 - 1 ∧
    u.core.ptrs 482 = w.core.ptrs 482 - 1 ∧ u.core.ptrs 483 = w.core.ptrs 483 - 1 ∧
    u.core.ptrs 484 = w.core.ptrs 484 + 1 := by
  intro u
  simp only [u, tpPost, B.sq, Stmt2.fin, pin, pde, ains_pinc, ains_pdec, Function.update_apply,
    Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, fun q hq => ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  split_ifs <;> first | rfl | omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tpStep_fin (y : MState) (site al pr lm ph : ℤ)
    (h1 : y.intMem (y.core.ptrs 478) = site) (h2 : y.intMem (y.core.ptrs 480) = al)
    (h3 : y.intMem (y.core.ptrs 479) = pr)
    (h4 : y.intMem (al + al + (al + al) + pr + y.core.ptrs 47) = lm)
    (h5 : y.intMem (al + al + (al + al) + pr + 20) = ph)
    (d1 : y.core.ptrs 480 ≠ y.core.ptrs 481) (d2 : y.core.ptrs 479 ≠ y.core.ptrs 481)
    (d3 : y.core.ptrs 479 ≠ y.core.ptrs 482)
    (d4 : al + al + (al + al) + pr + y.core.ptrs 47 ≠ y.core.ptrs 481)
    (d5 : al + al + (al + al) + pr + y.core.ptrs 47 ≠ y.core.ptrs 482)
    (d6 : al + al + (al + al) + pr + 20 ≠ y.core.ptrs 481)
    (d7 : al + al + (al + al) + pr + 20 ≠ y.core.ptrs 482)
    (d8 : al + al + (al + al) + pr + 20 ≠ y.core.ptrs 483) :
    let u := tpStep.fin y
    u.intMem = Function.update (Function.update (Function.update y.intMem (y.core.ptrs 481) site)
      (y.core.ptrs 482) al) (y.core.ptrs 483) lm ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧
    (∀ q, q < 476 ∨ 491 < q → u.core.ptrs q = y.core.ptrs q) ∧ u.core.ptrs 477 = y.core.ptrs 477 ∧
    u.core.ptrs 476 = (if y.core.ptrs 476 + ph ≤ y.core.ptrs 43 then y.core.ptrs 476 + ph
      else y.core.ptrs 476 + ph - y.core.ptrs 47) ∧
    u.core.ptrs 478 = y.core.ptrs 478 - 1 ∧ u.core.ptrs 479 = y.core.ptrs 479 - 1 ∧
    u.core.ptrs 480 = y.core.ptrs 480 - 1 ∧ u.core.ptrs 481 = y.core.ptrs 481 - 1 ∧
    u.core.ptrs 482 = y.core.ptrs 482 - 1 ∧ u.core.ptrs 483 = y.core.ptrs 483 - 1 ∧
    u.core.ptrs 484 = y.core.ptrs 484 + 1 := by
  intro u
  have e : u = (sq tpPost).fin ((Stmt2.ite 476 43 skp (psb 476 476 47)).fin ((sq tpPre).fin y)) := tpStep_eq y
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tpPre_fin y site al pr lm ph h1 h2 h3 h4 h5 d1 d2 d3 d4 d5 d6 d7 d8
  generalize (sq tpPre).fin y = z at e a1 a2 a3 a4 a5 a6
  obtain ⟨b1, b2, b3, b4, b5⟩ := tpIte_fin z
  generalize (Stmt2.ite 476 43 skp (psb 476 476 47)).fin z = w at e b1 b2 b3 b4 b5
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := tpPost_fin w
  rw [← e] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  have z43 : z.core.ptrs 43 = y.core.ptrs 43 := a4 43 (by omega)
  have z47 : z.core.ptrs 47 = y.core.ptrs 47 := a4 47 (by omega)
  refine ⟨by rw [c1, b1, a1], by rw [c2, b2, a2], by rw [c3, b3, a3], fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c4 q (by omega), b4 q (by omega), a4 q hq]
  · rw [c4 477 (by omega), b4 477 (by omega), a5 477 (by omega) (by omega)]
  · rw [c4 476 (by omega), b5, a6, z43, z47]
  · rw [c5, b4 _ (by omega), a5 _ (by omega) (by omega)]
  · rw [c6, b4 _ (by omega), a5 _ (by omega) (by omega)]
  · rw [c7, b4 _ (by omega), a5 _ (by omega) (by omega)]
  · rw [c8, b4 _ (by omega), a5 _ (by omega) (by omega)]
  · rw [c9, b4 _ (by omega), a5 _ (by omega) (by omega)]
  · rw [c10, b4 _ (by omega), a5 _ (by omega) (by omega)]
  · rw [c11, b4 _ (by omega), a5 _ (by omega) (by omega)]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma zb0 (k : ℕ) : zb k 0 = -10 := by simp [zb]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma zb1 (k : ℕ) : zb k 1 = -18 - 4 * (k : ℤ) := by simp [zb]; ring
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma zb3 (k : ℕ) : zb k 3 = -34 - 12 * (k : ℤ) := by simp [zb]; ring
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma zb4 (k : ℕ) : zb k 4 = -42 - 16 * (k : ℤ) := by simp [zb]; ring
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma phN_lt (a b : ℕ) : phN a b < 4 := by
  unfold phN LindbladStructLearn.Mach.A1.phexp; split_ifs <;> omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tab_lm {im : ℤ → ℤ} (h : A1.Tab im) (a b : ℕ) (ha : a < 4) (hb : b < 4) :
    im (4 + 4 * (a : ℤ) + b) = (lmN a b : ℤ) := by
  have := (h (f4 a) (f4 b)).1
  simp only [f4, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  rw [lmN]; simp only [f4, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact_mod_cast this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tab_ph {im : ℤ → ℤ} (h : A1.Tab im) (a b : ℕ) (ha : a < 4) (hb : b < 4) :
    im (20 + 4 * (a : ℤ) + b) = (phN a b : ℤ) := by
  have := (h (f4 a) (f4 b)).2
  simp only [f4, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  rw [phN]; simp only [f4, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact_mod_cast this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma mod4_step (A ph : ℕ) (hph : ph < 4) :
    (if ((A % 4 : ℕ) : ℤ) + ph ≤ 3 then ((A % 4 : ℕ) : ℤ) + ph else ((A % 4 : ℕ) : ℤ) + ph - 4) =
      (((A + ph) % 4 : ℕ) : ℤ) := by
  split_ifs <;> omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
set_option maxHeartbeats 1000000 in
lemma tpLoop_step (k : ℕ) (s : MState) (R : ℕ → ℕ) (c : ℕ) (hS : R 0 ≤ k)
    (h43 : s.core.ptrs 43 = 3) (h47 : s.core.ptrs 47 = 4)
    (hR0 : ∀ i ≤ 3 * k, s.intMem (zb k 0 - i) = R i)
    (hl2 : ∀ r < R 0, R (1 + 2 * k + r) < 4)
    (h3 : ∀ r ≤ k, s.intMem (zb k 3 - r) = (c / 4 ^ r % 4 : ℕ))
    (htab : A1.Tab s.intMem) (j : ℕ) (hj : j < R 0) (t : MState) (ht : TPinv1 k s R c j t) :
    Runs tpStep (tick t) (fun s1 => TPinv1 k s R c (j + 1) (tick s1)) 25 := by
  obtain ⟨⟨tp, tm, tr, t0, tc, tw, t481, t482, t483⟩, t484, t478, t479, t480, t476⟩ := ht
  refine Runs.of_fin (by simp [tpStep, B.sq, Stmt2.NoLoop, Plain, skp, psb, pcp, ps, pad, ild, ist, pde, pin])
    ?_ ((Stmt2.steps_le_msteps _ _).trans (by simp [tpStep, B.sq, Stmt2.msteps, skp, psb, pcp, ps, pad, ild,
      ist, pde, pin]))
  set al : ℕ := c / 4 ^ j % 4 with hal
  set pr : ℕ := R (1 + 2 * k + j) with hpr
  have hal4 : al < 4 := Nat.mod_lt _ (by norm_num)
  have hpr4 : pr < 4 := hl2 j hj
  have Z0 := zb0 k; have Z3 := zb3 k; have Z4 := zb4 k
  have hout : ∀ w : ℤ, (zb k 4 - 3 * k > w ∨ w > zb k 4) → t.intMem w = s.intMem w := fun w hw =>
    tw w (fun i hi e => by subst e; omega)
  have tp43 : t.core.ptrs 43 = 3 := (tp 43 (by omega)).trans h43
  have tp47 : t.core.ptrs 47 = 4 := (tp 47 (by omega)).trans h47
  have e1 : t.intMem (zb k 0 - 1 - j) = R (1 + j) := by
    rw [hout _ (by omega)]
    have := hR0 (1 + j) (by omega); push_cast at this; rw [← this]; congr 1; ring
  have e2 : t.intMem (zb k 3 - j) = al := by rw [hout _ (by omega)]; exact h3 j (by omega)
  have e3 : t.intMem (zb k 0 - 1 - 2 * k - j) = pr := by
    rw [hout _ (by omega)]
    have := hR0 (1 + 2 * k + j) (by omega); push_cast at this; rw [← this]; congr 1; ring
  have e4 : t.intMem ((al : ℤ) + al + (al + al) + pr + 4) = lmN al pr := by
    rw [hout _ (by omega), ← tab_lm htab al pr hal4 hpr4]; congr 1; ring
  have e5 : t.intMem ((al : ℤ) + al + (al + al) + pr + 20) = phN al pr := by
    rw [hout _ (by omega), ← tab_ph htab al pr hal4 hpr4]; congr 1; ring
  obtain ⟨u1, u2, u3, u4, u477, u5, u6, u7, u8, u9, u10, u11, u12⟩ :=
    tpStep_fin (tick t) (R (1 + j)) al pr (lmN al pr) (phN al pr)
      (by simp only [tick_intMem, tick_ptrs, t478]; exact e1)
      (by simp only [tick_intMem, tick_ptrs, t480]; exact e2)
      (by simp only [tick_intMem, tick_ptrs, t479]; exact e3)
      (by simp only [tick_intMem, tick_ptrs, tp47]; exact e4)
      (by simp only [tick_intMem, tick_ptrs]; exact e5)
      (by simp only [tick_ptrs, t480, t481]; omega) (by simp only [tick_ptrs, t479, t481]; omega)
      (by simp only [tick_ptrs, t479, t482]; omega) (by simp only [tick_ptrs, tp47, t481]; omega)
      (by simp only [tick_ptrs, tp47, t482]; omega) (by simp only [tick_ptrs, t481]; omega)
      (by simp only [tick_ptrs, t482]; omega) (by simp only [tick_ptrs, t483]; omega)
  unfold TPinv1 TPinv
  simp only [tick_intMem, tick_ptrs, tick_mem, tick_regs] at u1 u2 u3 u4 u477 u5 u6 u7 u8 u9 u10 u11 u12 ⊢
  rw [t481, t482, t483] at u1
  have hS1 : tpS k R c (j + 1) = tpS k R c j + phN al pr := by rw [tpS, tpS, Finset.sum_range_succ]
  refine ⟨⟨fun q hq => ?_, by rw [u2, tm], by rw [u3, tr], ?_, fun r hr => ?_, fun w hw => ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rcases hq with hq | hq
    · rw [u4 q (Or.inl hq), tp q (Or.inl hq)]
    · rcases Nat.lt_or_ge 491 q with h | h
      · rw [u4 q (Or.inr h), tp q (Or.inr hq)]
      · omega
  · rw [u1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), t0]
  · rw [u1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | h
    · obtain ⟨c1, c2, c3⟩ := tc r h
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), c1]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), c2]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), c3]
    · subst h
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          show zb k 4 - 1 - (r : ℤ) = zb k 4 - 1 - r by ring, Function.update_self, if_pos hj]
      · rw [Function.update_of_ne (by omega), show zb k 4 - 1 - k - (r : ℤ) = zb k 4 - 1 - k - r by ring,
          Function.update_self, if_pos hj]
      · rw [Function.update_self, if_pos hj]
  · rw [u1, Function.update_of_ne, Function.update_of_ne, Function.update_of_ne, tw w hw]
    · intro e; exact hw (1 + j) (by omega) (by rw [e]; push_cast; ring)
    · intro e; exact hw (1 + k + j) (by omega) (by rw [e]; push_cast; ring)
    · intro e; exact hw (1 + 2 * k + j) (by omega) (by rw [e]; push_cast; ring)
  · rw [u9, t481]; push_cast; ring
  · rw [u10, t482]; push_cast; ring
  · rw [u11, t483]; push_cast; ring
  · rw [u12, t484]; push_cast; ring
  · rw [u6, t478]; push_cast; ring
  · rw [u7, t479]; push_cast; ring
  · rw [u8, t480]; push_cast; ring
  · rw [u5]; simp only [t476, tp43, tp47]; rw [hS1]
    exact mod4_step _ _ (phN_lt _ _)
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma zfStep_fin (y : MState) :
    let u := (sq [ist 481 10, ist 482 10, ist 483 10, pde 481, pde 482, pde 483, pin 492]).fin y
    u.intMem = Function.update (Function.update (Function.update y.intMem (y.core.ptrs 481) (y.core.ptrs 10))
      (y.core.ptrs 482) (y.core.ptrs 10)) (y.core.ptrs 483) (y.core.ptrs 10) ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧
    (∀ q, q ≠ 481 → q ≠ 482 → q ≠ 483 → q ≠ 492 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 481 = y.core.ptrs 481 - 1 ∧ u.core.ptrs 482 = y.core.ptrs 482 - 1 ∧
    u.core.ptrs 483 = y.core.ptrs 483 - 1 ∧ u.core.ptrs 492 = y.core.ptrs 492 + 1 := by
  intro u
  simp only [u, B.sq, Stmt2.fin, ist, pin, pde, ains_pinc, ains_pdec, ains_istore, Function.update_apply,
    Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, fun q h1 h2 h3 h4 => ?_, trivial, trivial, trivial, trivial⟩
  simp only [h1, h2, h3, h4, if_false]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
set_option maxHeartbeats 1000000 in
lemma zfLoop_step (k : ℕ) (s : MState) (R : ℕ → ℕ) (c : ℕ) (hS : R 0 ≤ k) (h10 : s.core.ptrs 10 = 0)
    (j : ℕ) (hj : j < k - R 0) (t : MState) (ht : TPinv2 k s R c j t) :
    Runs (sq [ist 481 10, ist 482 10, ist 483 10, pde 481, pde 482, pde 483, pin 492]) (tick t)
      (fun s1 => TPinv2 k s R c (j + 1) (tick s1)) 7 := by
  obtain ⟨⟨tp, tm, tr, t0, tc, tw, t481, t482, t483⟩, t492, t476⟩ := ht
  refine Runs.of_fin (by simp [B.sq, Stmt2.NoLoop, Plain, ist, pde, pin])
    ?_ ((Stmt2.steps_le_msteps _ _).trans (by simp [B.sq, Stmt2.msteps, ist, pde, pin]))
  have Z4 := zb4 k
  have t10 : t.core.ptrs 10 = 0 := (tp 10 (by omega)).trans h10
  obtain ⟨u1, u2, u3, u4, u9, u10, u11, u12⟩ := zfStep_fin (tick t)
  unfold TPinv2 TPinv
  simp only [tick_intMem, tick_ptrs, tick_mem, tick_regs] at u1 u2 u3 u4 u9 u10 u11 u12 ⊢
  rw [t481, t482, t483, t10] at u1
  refine ⟨⟨fun q hq => ?_, by rw [u2, tm], by rw [u3, tr], ?_, fun r hr => ?_, fun w hw => ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · rw [u4 q (by omega) (by omega) (by omega) (by omega), tp q hq]
  · rw [u1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), t0]
  · rw [u1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show r < R 0 + j + 1 by omega) with h | h
    · obtain ⟨c1, c2, c3⟩ := tc r h
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), c1]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), c2]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), c3]
    · have hr0 : ¬ r < R 0 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          show zb k 4 - 1 - (r : ℤ) = zb k 4 - 1 - ((R 0 + j : ℕ) : ℤ) by rw [h],
          Function.update_self, if_neg hr0]; rfl
      · rw [Function.update_of_ne (by omega),
          show zb k 4 - 1 - k - (r : ℤ) = zb k 4 - 1 - k - ((R 0 + j : ℕ) : ℤ) by rw [h],
          Function.update_self, if_neg hr0]; rfl
      · rw [show zb k 4 - 1 - 2 * k - (r : ℤ) = zb k 4 - 1 - 2 * k - ((R 0 + j : ℕ) : ℤ) by rw [h],
          Function.update_self, if_neg hr0]; rfl
  · rw [u1, Function.update_of_ne, Function.update_of_ne, Function.update_of_ne, tw w hw]
    · intro e; exact hw (1 + (R 0 + j)) (by omega) (by rw [e]; push_cast; ring)
    · intro e; exact hw (1 + k + (R 0 + j)) (by omega) (by rw [e]; push_cast; ring)
    · intro e; exact hw (1 + 2 * k + (R 0 + j)) (by omega) (by rw [e]; push_cast; ring)
  · rw [u9, t481]; push_cast; ring
  · rw [u10, t482]; push_cast; ring
  · rw [u11, t483]; push_cast; ring
  · rw [u12, t492]; push_cast; ring
  · rw [u4 476 (by omega) (by omega) (by omega) (by omega), t476]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tpinv_final (k : ℕ) (s : MState) (R : ℕ → ℕ) (c : ℕ) (hS : R 0 ≤ k)
    (hz : ∀ r < k, R 0 ≤ r → R (1 + r) = 0) (t : MState) (ht : TPinv k s R c k t) :
    ∀ i ≤ 3 * k, t.intMem (zb k 4 - i) = tpD k R c i := by
  obtain ⟨-, -, -, t0, tc, -⟩ := ht
  intro i hi
  rcases pos_cases (k := k) i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [tpD_zero]; simpa using t0
  · rw [tpD_site k R c r hr]
    have := (tc r hr).1; push_cast at this ⊢
    rw [show zb k 4 - (1 + (r : ℤ)) = zb k 4 - 1 - r by ring, this]
    split_ifs with h
    · rfl
    · rw [hz r hr (by omega)]; rfl
  · rw [tpD_l1 k R c r hr]
    have := (tc r hr).2.1; push_cast at this ⊢
    rw [show zb k 4 - (1 + (k : ℤ) + r) = zb k 4 - 1 - k - r by ring, this]
  · rw [tpD_l2 k R c r hr]
    have := (tc r hr).2.2; push_cast at this ⊢
    rw [show zb k 4 - (1 + 2 * (k : ℤ) + r) = zb k 4 - 1 - 2 * k - r by ring, this]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
theorem TPBUILD_run (k : ℕ) (s : MState) (R : ℕ → ℕ) (c : ℕ) (hS : R 0 ≤ k)
    (h435 : s.core.ptrs 435 = R 0) (h46 : s.core.ptrs 46 = k) (h10 : s.core.ptrs 10 = 0)
    (h43 : s.core.ptrs 43 = 3) (h47 : s.core.ptrs 47 = 4)
    (hR0 : ∀ i ≤ 3 * k, s.intMem (zb k 0 - i) = R i)
    (hz : ∀ r < k, R 0 ≤ r → R (1 + r) = 0)
    (hl2 : ∀ r < R 0, R (1 + 2 * k + r) < 4)
    (h3 : ∀ r ≤ k, s.intMem (zb k 3 - r) = (c / 4 ^ r % 4 : ℕ))
    (htab : A1.Tab s.intMem) :
    Runs (TPBUILD k) s (fun s' => (∀ i ≤ 3 * k, s'.intMem (zb k 4 - i) = tpD k R c i) ∧
      s'.core.ptrs 476 = ((tpE k R c % 4 : ℕ) : ℤ) ∧
      (∀ w, (∀ i : ℕ, i ≤ 3 * k → w ≠ zb k 4 - i) → s'.intMem w = s.intMem w) ∧
      s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, q < 476 ∨ 492 < q → s'.core.ptrs q = s.core.ptrs q) (30 * k + 30) := by
  have Z0 := zb0 k; have Z3 := zb3 k; have Z4 := zb4 k
  simp only [TPBUILD, B.sq, zFill]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.seq_pred (Runs.forLoop (x := 435) (y := 484) (TPinv1 k s R c) (R 0) 25
    (fun j t ht => ⟨(ht.1.1 435 (by omega)).trans h435, ht.2.1⟩)
    (fun j hj t ht => tpLoop_step k s R c hS h43 h47 hR0 hl2 h3 htab j hj t ht) _ ?_) (fun u hu => ?_)
    (by norm_num; omega)
  · unfold TPinv1 TPinv
    simp only [ains_pset, ains_istore, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨⟨fun q hq => ?_, trivial, trivial, h435, fun r hr => absurd hr (Nat.not_lt_zero r), fun w hw => ?_,
      ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · split_ifs <;> first | rfl | omega
    · rw [if_neg (by have := hw 0 (by omega); simpa using this)]
    all_goals simp [tpS]
  · obtain ⟨sT, hT, rfl⟩ := hu
    refine Runs.ins_pred (by trivial) ?_ (by norm_num; omega)
    refine (Runs.loop (x := 46) (y := 492) (TPinv2 k s R c) (k - R 0) 7
      (fun j hj t ht => ⟨?_, zfLoop_step k s R c hS h10 j hj t ht⟩) (fun t ht => ?_) _ ?_).mono
      (fun s' hs' => ?_) (by norm_num; omega)
    · rw [ht.1.1 46 (by omega), h46, ht.2.1]; push_cast; omega
    · rw [ht.1.1 46 (by omega), h46, ht.2.1]; push_cast; omega
    · obtain ⟨⟨tp, tm, tr, t0, tc, tw, t481, t482, t483⟩, -, -, -, -, t476⟩ := hT
      simp only [pcp, ains_pcopy, tick_eq]
      refine ⟨⟨fun q hq => ?_, tm, tr, t0, fun r hr => tc r (by omega), tw, ?_, ?_, ?_⟩, ?_, ?_⟩
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact tp q hq
      · dsimp only; rw [Function.update_of_ne (by omega), t481]; simp
      · dsimp only; rw [Function.update_of_ne (by omega), t482]; simp
      · dsimp only; rw [Function.update_of_ne (by omega), t483]; simp
      · dsimp only; rw [Function.update_self, tp 435 (by omega), h435]; simp
      · dsimp only; rw [Function.update_of_ne (by omega), t476]
    · obtain ⟨sT2, ⟨hI, -, t476⟩, rfl⟩ := hs'
      have e : R 0 + (k - R 0) = k := by omega
      rw [e] at hI
      have hf := tpinv_final k s R c hS hz sT2 hI
      obtain ⟨tp, tm, tr, -, -, tw, -⟩ := hI
      exact ⟨hf, t476, tw, tm, tr, tp⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma Runs.ofEx {st : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : ∃ s' m, Exec2 st s s' m ∧ m ≤ c ∧ Q s') : Runs st s Q c := h
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma I_pow_mod (m : ℕ) : Complex.I ^ (m % 4) = Complex.I ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma ldL_fin (y : MState) (a b c d : ℕ) :
    let u := (sq (ldL a b c d)).fin y
    u.core.regs = Function.update (Function.update (Function.update (Function.update y.core.regs
      a (y.core.mem (y.core.ptrs 440 - y.core.ptrs 402))) b (y.core.mem (y.core.ptrs 440 - y.core.ptrs 402 + 1)))
      c (y.core.mem (y.core.ptrs 440 + 1))) d (y.core.mem (y.core.ptrs 440 + 1 + 1)) ∧
    u.core.mem = y.core.mem ∧ u.intMem = y.intMem ∧
    (∀ q, q ≠ 448 → q ≠ 449 → u.core.ptrs q = y.core.ptrs q) := by
  intro u
  simp only [u, ldL, B.sq, Stmt2.fin, psb, rld, pin, pcp, ains_psub, ains_load, ains_pinc, ains_pcopy,
    Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, fun q h1 h2 => ?_⟩
  simp only [h1, h2, if_false]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma ROTSUB_fin (y : MState) (e : ℕ) (he : e < 4) (h476 : y.core.ptrs 476 = e) (h10 : y.core.ptrs 10 = 0)
    (h11 : y.core.ptrs 11 = 1) (h45 : y.core.ptrs 45 = 2) :
    let u := ROTSUB.fin y
    (⟨u.core.regs 470, u.core.regs 471⟩ : ℂ) =
      ⟨y.core.regs 470, y.core.regs 471⟩ - Complex.I ^ e * ⟨y.core.regs 493, y.core.regs 494⟩ ∧
    (⟨u.core.regs 472, u.core.regs 473⟩ : ℂ) =
      ⟨y.core.regs 472, y.core.regs 473⟩ - Complex.I ^ e * ⟨y.core.regs 495, y.core.regs 496⟩ ∧
    (∀ q, q ≠ 470 → q ≠ 471 → q ≠ 472 → q ≠ 473 → u.core.regs q = y.core.regs q) ∧
    u.core.ptrs = y.core.ptrs ∧ u.core.mem = y.core.mem ∧ u.intMem = y.intMem := by
  intro u
  interval_cases e
  · have c1 : y.core.ptrs 476 ≤ y.core.ptrs 10 := by rw [h476, h10]; norm_num
    simp only [u, ROTSUB, Stmt2.fin, c1, if_true, B.sq, rsu, B.rad, ains_sub, ains_add, tick_eq,
      Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨?_, ?_, fun q h1 h2 h3 h4 => by simp only [h1, h2, h3, h4, if_false], trivial, trivial, trivial⟩
    all_goals apply Complex.ext <;> simp
  · have c1 : ¬ y.core.ptrs 476 ≤ y.core.ptrs 10 := by rw [h476, h10]; norm_num
    have c2 : y.core.ptrs 476 ≤ y.core.ptrs 11 := by rw [h476, h11]; norm_num
    simp only [u, ROTSUB, Stmt2.fin, c1, c2, if_true, if_false, B.sq, rsu, B.rad, ains_sub, ains_add, tick_eq,
      Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨?_, ?_, fun q h1 h2 h3 h4 => by simp only [h1, h2, h3, h4, if_false], trivial, trivial, trivial⟩
    all_goals apply Complex.ext <;> simp <;> ring
  · have c1 : ¬ y.core.ptrs 476 ≤ y.core.ptrs 10 := by rw [h476, h10]; norm_num
    have c2 : ¬ y.core.ptrs 476 ≤ y.core.ptrs 11 := by rw [h476, h11]; norm_num
    have c3 : y.core.ptrs 476 ≤ y.core.ptrs 45 := by rw [h476, h45]; norm_num
    simp only [u, ROTSUB, Stmt2.fin, c1, c2, c3, if_true, if_false, B.sq, rsu, B.rad, ains_sub, ains_add,
      tick_eq, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨?_, ?_, fun q h1 h2 h3 h4 => by simp only [h1, h2, h3, h4, if_false], trivial, trivial, trivial⟩
    all_goals apply Complex.ext <;> simp [pow_two] <;> ring
  · have c1 : ¬ y.core.ptrs 476 ≤ y.core.ptrs 10 := by rw [h476, h10]; norm_num
    have c2 : ¬ y.core.ptrs 476 ≤ y.core.ptrs 11 := by rw [h476, h11]; norm_num
    have c3 : ¬ y.core.ptrs 476 ≤ y.core.ptrs 45 := by rw [h476, h45]; norm_num
    simp only [u, ROTSUB, Stmt2.fin, c1, c2, c3, if_true, if_false, B.sq, rsu, B.rad, ains_sub, ains_add,
      tick_eq, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨?_, ?_, fun q h1 h2 h3 h4 => by simp only [h1, h2, h3, h4, if_false], trivial, trivial, trivial⟩
    all_goals apply Complex.ext <;> simp [pow_three] <;> ring
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma zone_frame {k : ℕ} (z m : ℕ) (hz : z ≤ 4) (hm : m ≤ 4 * k + 7) {im im' : ℤ → ℤ}
    (h : ∀ w, (∀ r : ℕ, r ≤ m → w ≠ zb k z - r) → im' w = im w) : ∀ w, ¬ InZones k w → im' w = im w :=
  fun w hw => h w (fun r hr e => hw (e ▸ zb_cell_inZones k z r hz (by omega)))
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tab_frame {k : ℕ} {im im' : ℤ → ℤ} (h : ∀ w, ¬ InZones k w → im' w = im w) (ht : A1.Tab im) :
    A1.Tab im' := by
  intro x y
  rw [h _ (fun hz => by unfold InZones at hz; omega), h _ (fun hz => by unfold InZones at hz; omega)]
  exact ht x y
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tabs_frame {k n : ℕ} {im im' : ℤ → ℤ} (h : ∀ w, ¬ InZones k w → im' w = im w) (ht : TabsOK k n im) :
    TabsOK k n im' := by
  intro i hi v hv
  rw [h _ (fun hz => by
    unfold InZones at hz
    have : (0 : ℤ) ≤ (i : ℤ) * ((n : ℤ) + k + 6) := by positivity
    omega)]
  exact ht i hi v hv
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma TPBODY_eq (k : ℕ) : TPBODY k = .seq (INC4 k 3) (.seq (TPBUILD k) (.seq (LOOK k 4) TBtail)) := rfl
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma TBtail_fin (y : MState) : TBtail.fin y = (pin 475).fin (ROTSUB.fin ((sq (ldL 493 494 495 496)).fin y)) := rfl
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
set_option maxHeartbeats 1000000 in
theorem TPBODY_run (k n : ℕ) (hn : 1 ≤ n) (p : ℤ) (t : MState) (R : ℕ → ℕ) (c : ℕ)
    (hR : InRange k n R) (hz : ∀ r < k, R 0 ≤ r → R (1 + r) = 0) (hc : c + 1 < 4 ^ R 0)
    (h10 : t.core.ptrs 10 = 0) (h11 : t.core.ptrs 11 = 1) (h12 : t.core.ptrs 12 = p)
    (h43 : t.core.ptrs 43 = 3) (h45 : t.core.ptrs 45 = 2) (h46 : t.core.ptrs 46 = k)
    (h47 : t.core.ptrs 47 = 4) (h402 : t.core.ptrs 402 = 2 * Dn k n p)
    (h405 : t.core.ptrs 405 = n + k + 6) (h447 : t.core.ptrs 447 = 3 * k + 1)
    (h435 : t.core.ptrs 435 = R 0) (h475 : t.core.ptrs 475 = c)
    (htab : A1.Tab t.intMem) (htabs : TabsOK k n t.intMem)
    (hR0 : ∀ i ≤ 3 * k, t.intMem (zb k 0 - i) = R i)
    (h3 : ∀ r ≤ k, t.intMem (zb k 3 - r) = (c / 4 ^ r % 4 : ℕ)) :
    Runs (TPBODY k) t (fun t' =>
      (∀ r ≤ k, t'.intMem (zb k 3 - r) = ((c + 1) / 4 ^ r % 4 : ℕ)) ∧
      (∀ i ≤ 3 * k, t'.intMem (zb k 0 - i) = R i) ∧
      (∀ w, (∀ r : ℕ, r ≤ k → w ≠ zb k 3 - r) → (∀ i : ℕ, i ≤ 3 * k → w ≠ zb k 4 - i) →
        t'.intMem w = t.intMem w) ∧ t'.core.mem = t.core.mem ∧
      (∀ q, q ≠ 470 → q ≠ 471 → q ≠ 472 → q ≠ 473 → q ≠ 493 → q ≠ 494 → q ≠ 495 → q ≠ 496 →
        t'.core.regs q = t.core.regs q) ∧
      (∀ q, q < 440 ∨ q = 447 ∨ (452 < q ∧ q < 475) ∨ 496 < q → t'.core.ptrs q = t.core.ptrs q) ∧
      t'.core.ptrs 475 = c + 1 ∧
      (⟨t'.core.regs 470, t'.core.regs 471⟩ : ℂ) = ⟨t.core.regs 470, t.core.regs 471⟩ -
        Complex.I ^ tpE k R (c + 1) * rdC t (scC k n p (oN k n (tpD k R (c + 1)))) ∧
      (⟨t'.core.regs 472, t'.core.regs 473⟩ : ℂ) = ⟨t.core.regs 472, t.core.regs 473⟩ -
        Complex.I ^ tpE k R (c + 1) * rdC t (recA k p (oN k n (tpD k R (c + 1))) + 1))
      (80 * k + 100) := by
  have hS := inRange_s hR
  have hc' : c + 1 < 4 ^ (k + 1) :=
    lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [TPBODY_eq]
  refine Runs.seq_pred (Runs.ofEx (INC4_run k 3 t h10 h45 c hc' h3)) (fun t1 h1 => ?_) (by omega)
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  have a2' := zone_frame (k := k) 3 k (by norm_num) (by omega) a2
  have a0 : ∀ i ≤ 3 * k, t1.intMem (zb k 0 - i) = R i := fun i hi => by
    rw [a2 _ (fun r hr => zb_cell_ne k 0 3 i r (by norm_num) (by omega) (by omega))]; exact hR0 i hi
  have P1 : ∀ q, (q < 450 ∨ 452 < q) → t1.core.ptrs q = t.core.ptrs q := fun q hq =>
    a5 q (by omega) (by omega) (by omega)
  refine Runs.seq_pred (TPBUILD_run k t1 R (c + 1) hS (by rw [P1 _ (by omega), h435])
    (by rw [P1 _ (by omega), h46]) (by rw [P1 _ (by omega), h10]) (by rw [P1 _ (by omega), h43])
    (by rw [P1 _ (by omega), h47]) a0 hz (fun r hr => inRange_l2 hR r (by omega)) a1
    (tab_frame a2' htab)) (fun t2 h2 => ?_) (by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  have b3' := zone_frame (k := k) 4 (3 * k) (by norm_num) (by omega) b3
  have P2 : ∀ q, (q < 450 ∨ (452 < q ∧ q < 476) ∨ 492 < q) → t2.core.ptrs q = t.core.ptrs q := fun q hq => by
    rw [b6 q (by omega), P1 q (by omega)]
  refine Runs.seq_pred (Runs.ofEx (LOOK_run k n 4 hn (by norm_num) t2 p (by rw [P2 _ (by omega), h12])
    (by rw [P2 _ (by omega), h405]) (by rw [P2 _ (by omega), h447])
    (tabs_frame (fun w hw => (b3' w hw).trans (a2' w hw)) htabs) (tpD k R (c + 1)) (tpD_inRange k R _ n hR) b1))
    (fun t3 h3' => ?_) (by omega)
  obtain ⟨c1, c2, c3, c4, c5⟩ := h3'
  have hst : TBtail.msteps ≤ 20 := by
    simp [TBtail, ldL, ROTSUB, B.sq, Stmt2.msteps, psb, rld, pin, pcp, rsu, B.rad]
  refine Runs.of_fin (by simp [TBtail, ldL, ROTSUB, B.sq, Stmt2.NoLoop, Plain, psb, rld, pin, pcp, rsu, B.rad])
    ?_ ((Stmt2.steps_le_msteps _ _).trans (hst.trans (by omega)))
  rw [TBtail_fin]
  obtain ⟨d1, d2, d3, d4⟩ := ldL_fin t3 493 494 495 496
  generalize (sq (ldL 493 494 495 496)).fin t3 = y1 at d1 d2 d3 d4
  have P3 : ∀ q, (q < 440 ∨ q = 447 ∨ (452 < q ∧ q < 476) ∨ 492 < q) → t3.core.ptrs q = t.core.ptrs q := fun q hq => by
    rw [c5 q (by omega), P2 q (by omega)]
  have y476 : y1.core.ptrs 476 = ((tpE k R (c + 1) % 4 : ℕ) : ℤ) := by
    rw [d4 476 (by omega) (by omega), c5 476 (by omega), b2]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ROTSUB_fin y1 _ (Nat.mod_lt _ (by norm_num)) y476
    (by rw [d4 _ (by omega) (by omega), P3 _ (by omega), h10])
    (by rw [d4 _ (by omega) (by omega), P3 _ (by omega), h11])
    (by rw [d4 _ (by omega) (by omega), P3 _ (by omega), h45])
  generalize ROTSUB.fin y1 = y2 at e1 e2 e3 e4 e5 e6
  rw [I_pow_mod] at e1 e2
  have regs3 : t3.core.regs = t.core.regs := by rw [c4, b5, a4]
  have mem3 : t3.core.mem = t.core.mem := by rw [c3, b4, a3]
  have im3 : t3.intMem = t2.intMem := c2
  have y440 : y1.core.ptrs 440 = recA k p (oN k n (tpD k R (c + 1))) := by rw [d4 _ (by omega) (by omega), c1]
  have y402 : y1.core.ptrs 402 = 2 * Dn k n p := by rw [d4 _ (by omega) (by omega), P3 _ (by omega), h402]
  have yr : ∀ q, q ≠ 493 → q ≠ 494 → q ≠ 495 → q ≠ 496 → y1.core.regs q = t.core.regs q := fun q h1 h2 h3 h4 => by
    rw [d1, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1, regs3]
  simp only [pin, Stmt2.fin, ains_pinc]
  refine ⟨fun r hr => ?_, fun i hi => ?_, fun w hw3 hw4 => ?_, ?_, fun q h1 h2 h3 h4 h5 h6 h7 h8 => ?_,
    fun q hq => ?_, ?_, ?_, ?_⟩
  · rw [e6, d3, im3, b3 _ (fun i hi => zb_cell_ne k 3 4 r i (by norm_num) (by omega) (by omega))]; exact a1 r hr
  · rw [e6, d3, im3, b3 _ (fun i' hi' => zb_cell_ne k 0 4 i i' (by norm_num) (by omega) (by omega))]
    exact a0 i hi
  · rw [e6, d3, im3, b3 w hw4, a2 w hw3]
  · rw [e5, d2, mem3]
  · rw [e3 q h1 h2 h3 h4, yr q h5 h6 h7 h8]
  · simp only [Function.update_apply]
    rw [if_neg (by omega), e4, d4 _ (by omega) (by omega), P3 q (by omega)]
  · simp only [Function.update_self]; rw [e4, d4 _ (by omega) (by omega), P3 _ (by omega), h475]
  · rw [e1, yr 470 (by omega) (by omega) (by omega) (by omega), yr 471 (by omega) (by omega) (by omega) (by omega)]
    rw [d1]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    rw [c1, P3 402 (by omega), h402, mem3]; rfl
  · rw [e2, yr 472 (by omega) (by omega) (by omega) (by omega), yr 473 (by omega) (by omega) (by omega) (by omega)]
    rw [d1]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
    rw [c1, mem3]; rfl
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma rdC_congr {s s' : MState} (h : s'.core.mem = s.core.mem) (w : ℤ) : rdC s' w = rdC s w := by
  simp only [rdC, h]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EPTP_eq (k : ℕ) : EPTP k = .seq (rcn 470 0) (.seq (rcn 471 0) (.seq (rcn 472 0) (.seq (rcn 473 0)
    (.seq (CLR k 3) (.seq (ps 474 1) (.seq (ps 538 0) (.seq (.loop 435 538 pw4)
    (.seq (pde 474) (.seq (ps 475 0) (.loop 474 475 (TPBODY k))))))))))) := rfl
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma pw4_fin (y : MState) :
    let u := pw4.fin y
    u.core.ptrs 474 = 4 * y.core.ptrs 474 ∧ u.core.ptrs 538 = y.core.ptrs 538 + 1 ∧
    (∀ q, q ≠ 474 → q ≠ 538 → u.core.ptrs q = y.core.ptrs q) ∧
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs := by
  intro u
  simp only [u, pw4, B.sq, Stmt2.fin, pad, pin, ains_padd, ains_pinc, Function.update_apply, Nat.reduceEqDiff,
    ↓reduceIte]
  refine ⟨by ring, trivial, fun q h1 h2 => by simp only [h1, h2, if_false], trivial, trivial, trivial⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
set_option maxHeartbeats 1000000 in
lemma EPinv_step (k n : ℕ) (hn : 1 ≤ n) (p : ℤ) (t : MState) (R : ℕ → ℕ)
    (hR : InRange k n R) (hz : ∀ r < k, R 0 ≤ r → R (1 + r) = 0)
    (h10 : t.core.ptrs 10 = 0) (h11 : t.core.ptrs 11 = 1) (h12 : t.core.ptrs 12 = p)
    (h43 : t.core.ptrs 43 = 3) (h45 : t.core.ptrs 45 = 2) (h46 : t.core.ptrs 46 = k)
    (h47 : t.core.ptrs 47 = 4) (h402 : t.core.ptrs 402 = 2 * Dn k n p)
    (h405 : t.core.ptrs 405 = n + k + 6) (h447 : t.core.ptrs 447 = 3 * k + 1)
    (h435 : t.core.ptrs 435 = R 0) (htab : A1.Tab t.intMem) (htabs : TabsOK k n t.intMem)
    (hR0 : ∀ i ≤ 3 * k, t.intMem (zb k 0 - i) = R i) (c : ℕ) (hc : c < 4 ^ R 0 - 1) (u : MState)
    (hu : EPinv k n p t R c u) :
    Runs (TPBODY k) (tick u) (fun s1 => EPinv k n p t R (c + 1) (tick s1)) (80 * k + 100) := by
  obtain ⟨u475, u474, u3, uw, um, ur, up, ux, uy⟩ := hu
  have uout : ∀ w, ¬ InZones k w → u.intMem w = t.intMem w := fun w hw =>
    uw w (fun r hr e => hw (e ▸ zb_cell_inZones k 3 r (by norm_num) (by omega)))
      (fun i hi e => hw (e ▸ zb_cell_inZones k 4 i (by norm_num) (by omega)))
  have P : ∀ q, q < 440 → u.core.ptrs q = t.core.ptrs q := fun q hq => up q (Or.inl hq)
  refine (TPBODY_run k n hn p (tick u) R c hR hz (by omega)
    (by rw [tick_ptrs, P _ (by omega), h10]) (by rw [tick_ptrs, P _ (by omega), h11])
    (by rw [tick_ptrs, P _ (by omega), h12]) (by rw [tick_ptrs, P _ (by omega), h43])
    (by rw [tick_ptrs, P _ (by omega), h45]) (by rw [tick_ptrs, P _ (by omega), h46])
    (by rw [tick_ptrs, P _ (by omega), h47]) (by rw [tick_ptrs, P _ (by omega), h402])
    (by rw [tick_ptrs, P _ (by omega), h405]) (by rw [tick_ptrs, up 447 (by omega), h447])
    (by rw [tick_ptrs, P _ (by omega), h435]) (by rw [tick_ptrs, u475])
    (tab_frame (fun w hw => by rw [tick_intMem]; exact uout w hw) htab)
    (tabs_frame (fun w hw => by rw [tick_intMem]; exact uout w hw) htabs)
    (fun i hi => by
      rw [tick_intMem, uw _ (fun r hr => zb_cell_ne k 0 3 i r (by norm_num) (by omega) (by omega))
        (fun i' hi' => zb_cell_ne k 0 4 i i' (by norm_num) (by omega) (by omega))]
      exact hR0 i hi)
    (fun r hr => by rw [tick_intMem]; exact u3 r hr)).mono (fun s1 h => ?_) le_rfl
  obtain ⟨v3, v0, vout, vm, vr, vp, v475, vx, vy⟩ := h
  simp only [tick_intMem, tick_ptrs, tick_mem, tick_regs] at v3 v0 vout vm vr vp v475 vx vy
  unfold EPinv
  simp only [tick_intMem, tick_ptrs, tick_mem, tick_regs]
  have hsum : ∀ f : ℕ → ℂ, ∑ c' ∈ Finset.Ico 1 (c + 1 + 1), f c' = ∑ c' ∈ Finset.Ico 1 (c + 1), f c' + f (c + 1) :=
    fun f => Finset.sum_Ico_succ_top (by omega) f
  refine ⟨by rw [v475]; push_cast; ring, by rw [vp 474 (by omega), u474], v3, fun w h3 h4 => ?_, by rw [vm, um],
    fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩
  · rw [vout w h3 h4, uw w h3 h4]
  · rw [vr q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ur q hq]
  · rw [vp q (by omega), up q (by omega)]
  · rw [vx, ux, hsum, rdC_congr (show (tick u).core.mem = t.core.mem from um)]; ring
  · rw [vy, uy, hsum, rdC_congr (show (tick u).core.mem = t.core.mem from um)]; ring
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
set_option maxHeartbeats 1000000 in
theorem EPTP_run (k n : ℕ) (hn : 1 ≤ n) (p : ℤ) (t : MState) (R : ℕ → ℕ)
    (hR : InRange k n R) (hz : ∀ r < k, R 0 ≤ r → R (1 + r) = 0)
    (h10 : t.core.ptrs 10 = 0) (h11 : t.core.ptrs 11 = 1) (h12 : t.core.ptrs 12 = p)
    (h43 : t.core.ptrs 43 = 3) (h45 : t.core.ptrs 45 = 2) (h46 : t.core.ptrs 46 = k)
    (h47 : t.core.ptrs 47 = 4) (h402 : t.core.ptrs 402 = 2 * Dn k n p)
    (h405 : t.core.ptrs 405 = n + k + 6) (h447 : t.core.ptrs 447 = 3 * k + 1)
    (h435 : t.core.ptrs 435 = R 0) (htab : A1.Tab t.intMem) (htabs : TabsOK k n t.intMem)
    (hR0 : ∀ i ≤ 3 * k, t.intMem (zb k 0 - i) = R i) :
    Runs (EPTP k) t (fun t' =>
      (∀ w, (∀ r : ℕ, r ≤ k → w ≠ zb k 3 - r) → (∀ i : ℕ, i ≤ 3 * k → w ≠ zb k 4 - i) →
        t'.intMem w = t.intMem w) ∧ t'.core.mem = t.core.mem ∧
      (∀ q, q < 470 ∨ (473 < q ∧ q < 493) ∨ 496 < q → t'.core.regs q = t.core.regs q) ∧
      (∀ q, q < 440 ∨ q = 447 ∨ (452 < q ∧ q < 474) ∨ (496 < q ∧ q ≠ 538) → t'.core.ptrs q = t.core.ptrs q) ∧
      (⟨t'.core.regs 470, t'.core.regs 471⟩ : ℂ) =
        - ∑ c ∈ Finset.Ico 1 (4 ^ R 0), Complex.I ^ tpE k R c * rdC t (scC k n p (oN k n (tpD k R c))) ∧
      (⟨t'.core.regs 472, t'.core.regs 473⟩ : ℂ) =
        - ∑ c ∈ Finset.Ico 1 (4 ^ R 0), Complex.I ^ tpE k R c * rdC t (recA k p (oN k n (tpD k R c)) + 1))
      (4 ^ k * (80 * k + 102) + 20 * k + 40) := by
  have hS := inRange_s hR
  have h4 : 4 ^ R 0 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hS
  have h41 : 1 ≤ 4 ^ R 0 := Nat.one_le_pow _ _ (by norm_num)
  rw [EPTP_eq]; simp only [rcn, ps, pde]
  have hX : (4 ^ R 0 - 1) * (80 * k + 100 + 2) ≤ 4 ^ k * (80 * k + 102) := Nat.mul_le_mul (by omega) le_rfl
  have hY : R 0 * (3 + 2) ≤ 5 * k := by omega
  · 
    refine Runs.ins_pred (i := .core (.const 470 0)) (by trivial) ?_ (by omega)
    refine Runs.ins_pred (i := .core (.const 471 0)) (by trivial) ?_ (by omega)
    refine Runs.ins_pred (i := .core (.const 472 0)) (by trivial) ?_ (by omega)
    refine Runs.ins_pred (i := .core (.const 473 0)) (by trivial) ?_ (by omega)
    refine Runs.seq_pred (Runs.ofEx (CLR_run k 3 _ (by simpa using h10) (by simpa using h46))) (fun t1 h1 => ?_)
      (by omega)
    obtain ⟨a1, a2, a3, a4, a5⟩ := h1
    simp only [ains_const] at a2 a3 a4 a5
    refine Runs.ins_pred (i := .core (.pset 474 1)) (by trivial) ?_ (by omega)
    refine Runs.ins_pred (i := .core (.pset 538 0)) (by trivial) ?_ (by omega)
    refine Runs.seq_pred (Runs.forLoop (x := 435) (y := 538)
      (fun j u => u.core.ptrs 538 = j ∧ u.core.ptrs 474 = ((4 ^ j : ℕ) : ℤ) ∧ u.intMem = t1.intMem ∧
        u.core.mem = t1.core.mem ∧ u.core.regs = t1.core.regs ∧
        ∀ q, q ≠ 474 → q ≠ 538 → u.core.ptrs q = t1.core.ptrs q) (R 0) 3
      (fun j u hu => ⟨by rw [hu.2.2.2.2.2 435 (by omega) (by omega), a5 435 (by omega) (by omega), h435],
        hu.1⟩) (fun j hj u hu => ?_) _ ?_) (fun t2 h2 => ?_) (by omega)
    · obtain ⟨u538, u474, ui, um, ur, up⟩ := hu
      refine Runs.of_fin (by simp [pw4, B.sq, Stmt2.NoLoop, Plain, pad, pin])
        ?_ ((Stmt2.steps_le_msteps _ _).trans (by simp [pw4, B.sq, Stmt2.msteps, pad, pin]))
      obtain ⟨v1, v2, v3, v4, v5, v6⟩ := pw4_fin (tick u)
      simp only [tick_intMem, tick_ptrs, tick_mem, tick_regs] at v1 v2 v3 v4 v5 v6 ⊢
      refine ⟨by rw [v2, u538]; push_cast; ring, by rw [v1, u474]; push_cast; ring, by rw [v4, ui],
        by rw [v5, um], by rw [v6, ur], fun q h1 h2 => by rw [v3 q h1 h2, up q h1 h2]⟩
    · simp only [ains_pset, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨by simp, by simp, trivial, trivial, trivial, fun q h1 h2 => by simp [h1, h2]⟩
    · obtain ⟨sT, ⟨u538, u474, ui, um, ur, up⟩, rfl⟩ := h2
      refine Runs.ins_pred (i := .core (.pdec 474)) (by trivial) ?_ (by omega)
      refine Runs.ins_pred (i := .core (.pset 475 0)) (by trivial) ?_ (by omega)
      refine (Runs.forLoop (x := 474) (y := 475) (EPinv k n p t R) (4 ^ R 0 - 1) (80 * k + 100)
        (fun c u hu => ⟨hu.2.1, hu.1⟩)
        (fun c hc u hu => EPinv_step k n hn p t R hR hz h10 h11 h12 h43 h45 h46 h47 h402 h405 h447 h435 htab
          htabs hR0 c hc u hu) _ ?_).mono (fun s' hs' => ?_) (by omega)
      · simp only [ains_pset, ains_pdec, tick_eq]
        refine ⟨by simp, ?_, fun r hr => ?_, fun w hw3 hw4 => ?_, ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩
        · simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, u474]; push_cast [h41]; ring
        · rw [ui, a1 r hr]; simp
        · rw [ui, a2 w hw3]
        · rw [um, a3]
        · rw [ur, a4]; simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        · simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), up q (by omega) (by omega), a5 q (by omega) (by omega)]
        · rw [ur, a4]; apply Complex.ext <;> simp
        · rw [ur, a4]; apply Complex.ext <;> simp
      · obtain ⟨sT2, ⟨-, -, -, uw, um2, ur2, up2, ux, uy⟩, rfl⟩ := hs'
        have e : 4 ^ R 0 - 1 + 1 = 4 ^ R 0 := by omega
        rw [e] at ux uy
        exact ⟨uw, um2, ur2, up2, ux, uy⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma restrD_hz (k : ℕ) (D : ℕ → ℕ) (u : ℕ) :
    ∀ r < k, restrD k D u 0 ≤ r → restrD k D u (1 + r) = 0 := by
  intro r hr h
  simp only [restrD] at h ⊢
  rw [compD_site k D _ _ _ r hr, if_neg (by rw [compD_zero] at h; omega)]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EPONE_fin (y : MState) :
    let u := EPONE.fin y
    u.core.regs = Function.update (Function.update (Function.update (Function.update y.core.regs 470 1) 471 0)
      472 1) 473 0 ∧ u.core.ptrs = y.core.ptrs ∧ u.core.mem = y.core.mem ∧ u.intMem = y.intMem := by
  intro u
  simp only [u, EPONE, B.sq, Stmt2.fin, rcn, ains_const]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EPLOOK_eq (k : ℕ) : EPLOOK k = .seq (LOOK k 0) (sq (ldL 470 471 472 473)) := rfl
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
set_option maxHeartbeats 1000000 in
theorem EPITE_run (k n : ℕ) (hn : 1 ≤ n) (p : ℤ) (tt : ℝ) (t : MState) (hU : UCtx k n p tt t)
    (D : ℕ → ℕ) (hD : InRange k n D) (u : ℕ)
    (h433 : t.core.ptrs 433 = u)
    (h435 : t.core.ptrs 435 = restrD k D u 0)
    (h436 : t.core.ptrs 436 = (if l1Z k (restrD k D u) then 1 else 0))
    (hR0 : ∀ i ≤ 3 * k, t.intMem (zb k 0 - i) = restrD k D u i) :
    Runs (.ite 433 10 EPONE (.ite 436 10 (EPLOOK k) (EPTP k))) t (EPIq k n p t D u) (cIT k) := by
  have hRr := restrD_inRange k n hn D hD u
  by_cases hu : u = 0
  · refine (Runs.ite_t (by rw [h433, hU.p10, hu]; rfl) (Runs.of_fin (by simp [EPONE, B.sq, Stmt2.NoLoop, Plain, rcn])
      (Q := EPIq k n p t D u) ?_ (Stmt2.steps_le_msteps _ _))).mono (fun _ h => h) ?_
    · obtain ⟨e1, e2, e3, e4⟩ := EPONE_fin (tick t)
      simp only [tick_regs, tick_ptrs, tick_mem, tick_intMem] at e1 e2 e3 e4
      refine ⟨fun w _ _ => by rw [e4], e3, fun q hq => ?_, fun q _ => by rw [e2], ?_, ?_⟩
      · rw [e1]; simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [e1]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, EPm, hu, if_true]
        apply Complex.ext <;> simp
      · rw [e1]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, EPm, hu, if_true]
        apply Complex.ext <;> simp
    · have : EPONE.msteps = 4 := by simp [EPONE, B.sq, Stmt2.msteps, rcn]
      rw [this, cIT]; omega
  · have hc1 : ¬ t.core.ptrs 433 ≤ t.core.ptrs 10 := by rw [h433, hU.p10]; omega
    refine (Runs.ite_f hc1 ?_).mono (fun _ h => h) (show cIT k - 2 + 2 ≤ cIT k by unfold cIT; omega)
    by_cases hl : l1Z k (restrD k D u) = true
    · have hc2 : ¬ (tick t).core.ptrs 436 ≤ (tick t).core.ptrs 10 := by
        rw [tick_ptrs, h436, hU.p10, if_pos hl]; omega
      refine (Runs.ite_f hc2 ?_).mono (fun _ h => h) (show cIT k - 4 + 2 ≤ cIT k - 2 by unfold cIT; omega)
      refine (EPTP_run k n hn p (tick (tick t)) (restrD k D u) hRr (restrD_hz k D u)
        hU.p10 hU.p11 hU.p12 hU.p43 hU.p45 hU.p46 hU.p47 hU.p402 hU.p405 hU.p447 h435 hU.tab hU.tabs hR0).mono
        (fun t2 h => ?_) (by unfold cIT; omega)
      obtain ⟨v1, v2, v3, v4, v5, v6⟩ := h
      unfold EPIq
      simp only [tick_intMem, tick_ptrs, tick_mem, tick_regs] at v1 v2 v3 v4 v5 v6 ⊢
      refine ⟨v1, v2, v3, fun q hq => v4 q (by omega), ?_, ?_⟩
      · rw [v5]; simp only [EPm, hu, if_false, hl, if_true]; rfl
      · rw [v6]; simp only [EPm, hu, if_false, hl, if_true]; rfl
    · have hc2 : (tick t).core.ptrs 436 ≤ (tick t).core.ptrs 10 := by
        rw [tick_ptrs, h436, hU.p10, if_neg hl]
      refine (Runs.ite_t hc2 ?_).mono (fun _ h => h) (show cIT k - 3 + 1 ≤ cIT k - 2 by unfold cIT; omega)
      rw [EPLOOK_eq]
      refine Runs.seq_pred (Runs.ofEx (LOOK_run k n 0 hn (by norm_num) (tick (tick t)) p hU.p12 hU.p405 hU.p447
        hU.tabs (restrD k D u) hRr hR0)) (fun t3 h3 => ?_) (by unfold cIT; omega)
      obtain ⟨c1, c2, c3, c4, c5⟩ := h3
      refine Runs.of_fin (by simp [ldL, B.sq, Stmt2.NoLoop, Plain, psb, rld, pin, pcp]) ?_
        ((Stmt2.steps_le_msteps _ _).trans (by simp [ldL, B.sq, Stmt2.msteps, psb, rld, pin, pcp]; unfold cIT; omega))
      obtain ⟨d1, d2, d3, d4⟩ := ldL_fin t3 470 471 472 473
      simp only [tick_intMem, tick_ptrs, tick_mem, tick_regs] at c1 c2 c3 c4 c5
      unfold EPIq
      simp only [tick_intMem, tick_ptrs, tick_mem, tick_regs]
      have P : ∀ q, (q < 440 ∨ 446 < q) → q ≠ 448 → q ≠ 449 →
          ((sq (ldL 470 471 472 473)).fin t3).core.ptrs q = t.core.ptrs q := fun q h1 h2 h3 => by
        rw [d4 q h2 h3, c5 q h1]
      refine ⟨fun w _ _ => by rw [d3, c2], by rw [d2, c3], fun q hq => ?_, fun q hq => P q (by omega) (by omega)
        (by omega), ?_, ?_⟩
      · rw [d1]; simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), c4]
      · rw [d1]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
        simp only [EPm, hu, if_false, hl, Bool.false_eq_true]
        rw [c1, c5 402 (by omega), hU.p402, c3]; rfl
      · rw [d1]; simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
        simp only [EPm, hu, if_false, hl, Bool.false_eq_true]
        rw [c1, c3]; rfl
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma STOREEP_fin (y : MState) :
    let u := STOREEP.fin y
    u.core.mem = Function.update (Function.update (Function.update (Function.update y.core.mem
      (y.core.ptrs 434) (y.core.regs 470)) (y.core.ptrs 434 + 1) (y.core.regs 471))
      (y.core.ptrs 434 + 1 + 1) (y.core.regs 472)) (y.core.ptrs 434 + 1 + 1 + 1) (y.core.regs 473) ∧
    u.core.regs = y.core.regs ∧ u.intMem = y.intMem ∧ (∀ q, q ≠ 469 → u.core.ptrs q = y.core.ptrs q) := by
  intro u
  simp only [u, STOREEP, B.sq, Stmt2.fin, rst, pcp, pin, ains_store, ains_pcopy, ains_pinc,
    Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, fun q hq => by simp only [hq, if_false]⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tl3_fin (y : MState) :
    let u := tl3.fin y
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.intMem = y.intMem ∧
    u.core.ptrs 433 = y.core.ptrs 433 + 1 ∧ u.core.ptrs 434 = y.core.ptrs 434 - 8 ∧
    (∀ q, q ≠ 433 → q ≠ 434 → q ≠ 468 → u.core.ptrs q = y.core.ptrs q) := by
  intro u
  simp only [u, tl3, B.sq, Stmt2.fin, ps, pin, psb, ains_pset, ains_pinc, ains_psub,
    Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, trivial, trivial, fun q h1 h2 h3 => by simp only [h1, h2, h3, if_false]⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EPBODY_eq (k : ℕ) : EPBODY k = .seq (RESTR k 1) (.seq (.ite 433 10 EPONE (.ite 436 10 (EPLOOK k) (EPTP k)))
    (.seq STOREEP (.seq (INC k 1) tl3))) := rfl
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma exOf_eq {k n : ℕ} {p : ℤ} {s0 t : MState} (hp : 36 ≤ p) (h : EF k n p s0 t) :
    exOf k n p t = exOf k n p s0 := by
  funext j
  simp only [exOf, rdC]
  rw [h.mem _ (by simpa using notMb_sc k n p hp j 0 le_rfl), h.mem _ (notMb_sc k n p hp j 1 (by norm_num))]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma elOf_eq {k n : ℕ} {p : ℤ} {s0 t : MState} (hp : 36 ≤ p) (h : EF k n p s0 t) :
    elOf k p t = elOf k p s0 := by
  funext j
  simp only [elOf, rdC]
  rw [h.mem _ (notMb_rec k n p hp j 1 (by norm_num)),
    h.mem _ (by rw [add_assoc]; exact notMb_rec k n p hp j (1 + 1) (by norm_num))]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
set_option maxHeartbeats 2000000 in
theorem EPBODY_step (k n : ℕ) (hn : 1 ≤ n) (p : ℤ) (tt : ℝ) (s0 : MState) (hU0 : UCtx k n p tt s0)
    (j : ℕ) (hj : j < Kc k n) (hidx : isIdxD k (Dseq k n j)) (h410 : s0.core.ptrs 410 = recA k p j)
    (h431 : s0.core.ptrs 431 = Dseq k n j 0) (u : ℕ) (hu : u < 2 ^ (Dseq k n j 0)) (t : MState)
    (hI : EPPinv k n p s0 (Dseq k n j) u t) :
    Runs (EPBODY k) (tick t) (fun t1 => EPPinv k n p s0 (Dseq k n j) (u + 1) (tick t1)) (cBD k) := by
  obtain ⟨hE, t432, t433, t434, tb, tblk⟩ := hI
  have hD := Dseq_inRange k n hn j
  have hS := inRange_s hD
  have h2k : 2 ^ Dseq k n j 0 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hS
  have hp := hU0.hp
  have hE0 : EF k n p s0 (tick t) := hE.tick
  have hU := UCtx.of_EF hU0 hE0
  rw [EPBODY_eq]
  refine Runs.seq_pred (Runs.ofEx (RESTR_run k n 1 hn (Or.inl rfl) (tick t) p (by omega) j hj hidx.1 hU.recs
    (by rw [hE0.ptrs 410 (by unfold Kp; omega), h410]) (by rw [hE0.ptrs 431 (by unfold Kp; omega), h431])
    hU.p46 hU.p10 u (fun r hr => tb r (by omega)))) (fun t1 h1 => ?_) (by simp only [cBD, cIT]; omega)
  obtain ⟨r0, r435, r436, -, rI, rM, rR, rP⟩ := h1
  have hE1 : EF k n p s0 t1 := hE0.step (fun q hq => rP q (by unfold Kp at hq; omega))
    (fun q _ => by rw [rR]) (fun w hw => rI w (fun i hi e => hw (e ▸ zb_cell_inZones k 0 i (by norm_num)
      (by omega)))) (fun w _ => by rw [rM])
  have hU1 := UCtx.of_EF hU0 hE1
  refine Runs.seq_pred (EPITE_run k n hn p tt t1 hU1 (Dseq k n j) hD u (by rw [rP 433 (by omega)]; exact t433)
    r435 r436 r0) (fun t2 h2 => ?_) (by simp only [cBD, cIT]; omega)
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := h2
  have hE2 : EF k n p s0 t2 := hE1.step (fun q hq => i4 q (by unfold Kp at hq; omega))
    (fun q hq => i3 q (by unfold Kr at hq; omega))
    (fun w hw => i1 w (fun r hr e => hw (e ▸ zb_cell_inZones k 3 r (by norm_num) (by omega)))
      (fun i hi e => hw (e ▸ zb_cell_inZones k 4 i (by norm_num) (by omega)))) (fun w _ => by rw [i2])
  rw [exOf_eq hp hE1] at i5
  rw [elOf_eq hp hE1] at i6
  
  have P2 : ∀ q, q < 435 → t2.core.ptrs q = t.core.ptrs q := fun q hq => by
    rw [i4 q (by omega), rP q (by omega)]; rfl
  have hst : STOREEP.msteps = 8 := by simp [STOREEP, B.sq, Stmt2.msteps, rst, pcp, pin]
  have t24 : t2.core.ptrs 434 = mbC k n p u := by rw [P2 434 (by omega), t434]
  refine Runs.seq_pred (Runs.of_fin (by simp [STOREEP, B.sq, Stmt2.NoLoop, Plain, rst, pcp, pin]) (Q := fun x =>
    x = STOREEP.fin t2) rfl (Stmt2.steps_le_msteps _ _)) (fun t3 h3 => ?_)
    (by simp only [hst, cBD, cIT]; omega)
  obtain ⟨s1, s2, s3, s4⟩ := STOREEP_fin t2
  rw [← h3] at s1 s2 s3 s4
  have hu1 : u + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have zb1 : ∀ r ≤ k, t3.intMem (zb k 1 - r) = bit u r := fun r hr => by
    rw [s3, i1 _ (fun r' hr' => zb_cell_ne k 1 3 r r' (by norm_num) (by omega) (by omega))
      (fun i hi => zb_cell_ne k 1 4 r i (by norm_num) (by omega) (by omega)),
      rI _ (fun i hi => zb_cell_ne k 1 0 r i (by norm_num) (by omega) (by omega))]
    exact tb r hr
  have t3p : ∀ q, q < 435 → t3.core.ptrs q = t.core.ptrs q := fun q hq => by rw [s4 q (by omega), P2 q hq]
  have t310 : t3.core.ptrs 10 = 0 := by rw [t3p 10 (by omega), hE.ptrs 10 (by unfold Kp; omega), hU0.p10]
  have t311 : t3.core.ptrs 11 = 1 := by rw [t3p 11 (by omega), hE.ptrs 11 (by unfold Kp; omega), hU0.p11]
  refine Runs.seq_pred (Runs.ofEx (INC_run k 1 t3 t310 t311
    u hu1 zb1)) (fun t4 h4 => ?_) (by simp only [cBD, cIT, hst]; omega)
  obtain ⟨n1, n2, n3, n4, n5⟩ := h4
  refine Runs.of_fin (by simp [tl3, B.sq, Stmt2.NoLoop, Plain, ps, pin, psb]) ?_
    ((Stmt2.steps_le_msteps _ _).trans (by simp [tl3, B.sq, Stmt2.msteps, ps, pin, psb]; simp only [cBD, cIT, hst]; omega))
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := tl3_fin t4
  generalize tl3.fin t4 = t5 at l1 l2 l3 l4 l5 l6
  have t34 : t3.core.ptrs 434 = mbC k n p u := by rw [t3p 434 (by omega), t434]
  have hmb : ∀ i : ℕ, i < 4 → ¬ NotMb k n p (mbC k n p u + i) := fun i hi h =>
    h u (by omega) i (by omega) rfl
  unfold EPPinv
  simp only [tick_intMem, tick_ptrs, tick_mem, tick_regs]
  refine ⟨EF.tick ⟨fun q hq => ?_, fun q hq => ?_, fun w hw => ?_, fun w hw => ?_⟩, ?_, ?_, ?_, fun r hr => ?_,
    fun v hv => ?_⟩
  · rw [l6 q (by unfold Kp at hq; omega) (by unfold Kp at hq; omega) (by unfold Kp at hq; omega),
      n5 q (by unfold Kp at hq; omega) (by unfold Kp at hq; omega) (by unfold Kp at hq; omega),
      s4 q (by unfold Kp at hq; omega)]
    exact hE2.ptrs q hq
  · rw [l2, n4, s2]; exact hE2.regs q hq
  · rw [l3, n2 w (fun r hr e => hw (e ▸ zb_cell_inZones k 1 r (by norm_num) (by omega))), s3]
    exact hE2.int w hw
  · rw [l1, n3, s1, t24]
    have hne : ∀ c : ℤ, 0 ≤ c → c < 4 → w ≠ mbC k n p u + c := fun c h0 h1 e =>
      hw u (by omega) c.toNat (by omega) (by rw [e]; congr 1; omega)
    rw [Function.update_of_ne (hne 3 (by norm_num) (by norm_num) |>.trans_eq (by ring) |> Ne.symm |>.symm),
      Function.update_of_ne (hne 2 (by norm_num) (by norm_num) |>.trans_eq (by ring)),
      Function.update_of_ne (hne 1 (by norm_num) (by norm_num)),
      Function.update_of_ne (hne 0 (by norm_num) (by norm_num) |>.trans_eq (by ring))]
    exact hE2.mem w hw
  · rw [l6 432 (by omega) (by omega) (by omega), n5 432 (by omega) (by omega) (by omega), t3p 432 (by omega), t432]
  · rw [l4, n5 433 (by omega) (by omega) (by omega), t3p 433 (by omega), t433]; push_cast; ring
  · rw [l5, n5 434 (by omega) (by omega) (by omega), t34]; unfold mbC; push_cast; ring
  · rw [l3]; exact n1 r hr
  · have m5 : (tick t5).core.mem = t3.core.mem := by rw [tick_mem, l1, n3]
    rw [rdC_congr m5, rdC_congr m5]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | h
    · obtain ⟨b1, b2⟩ := tblk v h
      have hne2 : ∀ i : ℕ, i < 8 → ∀ c : ℤ, 0 ≤ c → c < 4 → mbC k n p v + i ≠ mbC k n p u + c := by
        intro i hi c h0 h1; unfold mbC; omega
      have key : ∀ i : ℕ, i < 8 → t3.core.mem (mbC k n p v + i) = t.core.mem (mbC k n p v + i) := by
        intro i hi
        rw [s1, t24, Function.update_of_ne ((hne2 i hi 3 (by norm_num) (by norm_num)).trans_eq (by ring)),
          Function.update_of_ne ((hne2 i hi 2 (by norm_num) (by norm_num)).trans_eq (by ring)),
          Function.update_of_ne (hne2 i hi 1 (by norm_num) (by norm_num)),
          Function.update_of_ne ((hne2 i hi 0 (by norm_num) (by norm_num)).trans_eq (by ring)), i2, rM]
        rfl
      refine ⟨?_, ?_⟩
      · rw [← b1]; simp only [rdC]
        rw [show mbC k n p v = mbC k n p v + ((0 : ℕ) : ℤ) by simp, key 0 (by norm_num)]
        rw [show mbC k n p v + ((0 : ℕ) : ℤ) + 1 = mbC k n p v + ((1 : ℕ) : ℤ) by push_cast; ring, key 1 (by norm_num)]
      · rw [← b2]; simp only [rdC]
        rw [show mbC k n p v + 2 = mbC k n p v + ((2 : ℕ) : ℤ) by simp, key 2 (by norm_num),
          show mbC k n p v + ((2 : ℕ) : ℤ) + 1 = mbC k n p v + ((3 : ℕ) : ℤ) by push_cast; ring,
          key 3 (by norm_num)]
    · subst h
      refine ⟨?_, ?_⟩
      · rw [← i5]; simp only [rdC, s1, t24, Function.update_apply]
        apply Complex.ext <;> simp [add_assoc]
      · rw [← i6]; simp only [rdC, s1, t24, Function.update_apply]
        apply Complex.ext <;> simp [add_assoc]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EPP_eq (k : ℕ) : EPP k = .seq POW2 (.seq (CLR k 1) (.seq (ps 433 0) (.seq (pcp 434 404)
    (.loop 432 433 (EPBODY k))))) := rfl
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma costEP (k d : ℕ) (hd : d ≤ k) :
    4 * d + 4 + (5 * k + 10) + 1 + 1 + (2 ^ d * (cBD k + 2) + 1) ≤ cEP k := by
  have h2 : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hd
  have h8 : 2 ^ k * 4 ^ k = 8 ^ k := by rw [← mul_pow]; norm_num
  have h28 : 2 ^ k ≤ 8 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hA : 2 ^ d * (cBD k + 2) ≤ 2 ^ k * (cBD k + 2) := Nat.mul_le_mul_right _ h2
  have hB : 2 ^ k * (cBD k + 2) ≤ 8 ^ k * (150 * k + 244) := by
    unfold cBD
    have : 2 ^ k * (4 ^ k * (80 * k + 102) + 70 * k + 140 + 2) =
        8 ^ k * (80 * k + 102) + 2 ^ k * (70 * k + 142) := by rw [← h8]; ring
    rw [this]; nlinarith
  have hC : cEP k = 80000 * (k + 1) ^ 2 * 8 ^ k := by unfold cEP; rw [pow_succ]; ring
  rw [hC]; nlinarith
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
open PB
set_option maxHeartbeats 1000000 in
theorem EPP_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t : ℝ) (s : MState) (hU : UCtx k n p t s)
    (j : ℕ) (hj : j < Kc k n) (hidx : isIdxD k (Dseq k n j)) (h410 : s.core.ptrs 410 = recA k p j)
    (h431 : s.core.ptrs 431 = Dseq k n j 0) :
    ∃ s' m, Exec2 (EPP k) s s' m ∧ m ≤ cEP k ∧ UCtx k n p t s' ∧
      s'.core.ptrs 410 = s.core.ptrs 410 ∧ s'.core.ptrs 411 = s.core.ptrs 411 ∧
      s'.core.ptrs 431 = s.core.ptrs 431 ∧ s'.core.ptrs 432 = 2 ^ (Dseq k n j 0) ∧
      (∀ u < 2 ^ (Dseq k n j 0), rdC s' (mbC k n p u) = EPm k n (exOf k n p s) (Dseq k n j) u ∧
        rdC s' (mbC k n p u + 2) = EPm k n (elOf k p s) (Dseq k n j) u) ∧
      (∀ w, (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → s'.core.mem w = s.core.mem w) ∧
      (∀ w, ¬ InZones k w → s'.intMem w = s.intMem w) ∧
      (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q) := by
  have hD := Dseq_inRange k n hn j
  have hS := inRange_s hD
  have hc := costEP k _ hS
  change Runs (EPP k) s _ (cEP k)
  rw [EPP_eq]
  refine Runs.seq_pred (Runs.ofEx (POW2_run s _ h431)) (fun s1 h1 => ?_) (by omega)
  obtain ⟨p1, p2, p3, p4, p5⟩ := h1
  refine Runs.seq_pred (Runs.ofEx (CLR_run k 1 s1 (by rw [p5 10 (by omega) (by omega)]; exact hU.p10)
    (by rw [p5 46 (by omega) (by omega)]; exact hU.p46))) (fun s2 h2 => ?_) (by omega)
  obtain ⟨c1, c2, c3, c4, c5⟩ := h2
  have P : ∀ q, q ≠ 432 → q ≠ 536 → q ≠ 450 → q ≠ 451 → s2.core.ptrs q = s.core.ptrs q := fun q a b c d => by
    rw [c5 q c d, p5 q a b]
  refine Runs.ins_pred (i := .core (.pset 433 0)) (by trivial) ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pcopy 434 404)) (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 432) (y := 433) (EPPinv k n p s (Dseq k n j)) (2 ^ Dseq k n j 0) (cBD k)
    (fun u x hx => ⟨hx.2.1, hx.2.2.1⟩)
    (fun u hu x hx => EPBODY_step k n hn p t s hU j hj hidx h410 h431 u hu x hx) _ ?_).mono
    (fun s' hs' => ?_) (by omega)
  · simp only [ains_pset, ains_pcopy]
    refine ⟨⟨fun q hq => ?_, fun q _ => by rw [c4, p4], fun w hw => ?_, fun w _ => by rw [c3, p3]⟩, ?_, ?_, ?_,
      fun r hr => ?_, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
    · simp only [Function.update_apply]
      rw [if_neg (by unfold Kp at hq; omega), if_neg (by unfold Kp at hq; omega),
        P q (by unfold Kp at hq; omega) (by unfold Kp at hq; omega) (by unfold Kp at hq; omega)
          (by unfold Kp at hq; omega)]
    · rw [c2 w (fun r hr e => hw (e ▸ zb_cell_inZones k 1 r (by norm_num) (by omega))), p2]
    · simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [c5 432 (by omega) (by omega), p1]; push_cast; ring
    · simp
    · simp only [Function.update_self]
      rw [Function.update_of_ne (by omega), P 404 (by omega) (by omega) (by omega) (by omega), hU.p404]
      unfold mbC; simp
    · rw [c1 r hr]; simp [bit]
  · obtain ⟨sT, ⟨hE, t432, -, -, -, tblk⟩, rfl⟩ := hs'
    have hE' := hE.tick
    refine ⟨UCtx.of_EF hU hE', hE'.ptrs 410 (by unfold Kp; omega), hE'.ptrs 411 (by unfold Kp; omega),
      hE'.ptrs 431 (by unfold Kp; omega), by rw [tick_ptrs, t432]; push_cast; ring, fun u hu => ?_,
      fun w hw => hE'.mem w hw, fun w hw => hE'.int w hw, fun q hq => hE'.ptrs q (by unfold Kp; omega),
      fun q hq => hE'.regs q (by unfold Kr; omega)⟩
    rw [rdC_congr (show (tick sT).core.mem = sT.core.mem from rfl),
      rdC_congr (show (tick sT).core.mem = sT.core.mem from rfl)]
    exact tblk u hu
end LindbladStructLearn.Mach.M11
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
lemma keepL_lt {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} (h : r ∈ keepL D keep) : r < D 0 := by
  unfold keepL at h; simp only [List.mem_filter, List.mem_range] at h; exact h.1
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma keepL_len (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma getD_mem' {L : List ℕ} {i : ℕ} (h : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_zero (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) :
    compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_site (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + r) =
      if r < (keepL D keep).length then D (1 + (keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_pos (by omega)]; simp
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_l1 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + k + r) =
      if r < (keepL D keep).length then f1 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + k + r - 1 - k = r by omega]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_l2 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + 2 * k + r) =
      if r < (keepL D keep).length then f2 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + 2 * k + r - 1 - 2 * k = r by omega]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_inRange (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : Rec.InRange k n D) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
    (h1 : ∀ r < D 0, f1 r < 4) (h2 : ∀ r < D 0, f2 r < 4) : Rec.InRange k n (compD k D keep f1 f2) := by
  have hs : D 0 ≤ k := Rec.s_le hD
  intro i hi
  rcases Rec.pos_cases i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [compD_zero]; unfold Rec.rad; simp; have := keepL_len D keep; omega
  · rw [compD_site _ _ _ _ _ hr]
    split_ifs with h
    · have hm := keepL_lt (getD_mem' h)
      have := hD (1 + (keepL D keep).getD r 0) (by omega)
      unfold Rec.rad at this ⊢; rwa [if_neg (by omega), if_pos (by omega)] at this ⊢
    · exact Rec.rad_pos k n hn _
  · unfold Rec.rad
    rw [if_neg (show 1 + k + r ≠ 0 by omega), if_neg (show ¬ 1 + k + r ≤ k by omega), compD_l1 _ _ _ _ _ hr]
    split_ifs with h
    · exact h1 _ (keepL_lt (getD_mem' h))
    · norm_num
  · unfold Rec.rad
    rw [if_neg (show 1 + 2 * k + r ≠ 0 by omega), if_neg (show ¬ 1 + 2 * k + r ≤ k by omega),
      compD_l2 _ _ _ _ _ hr]
    split_ifs with h
    · exact h2 _ (keepL_lt (getD_mem' h))
    · norm_num
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma letter_lt {D : ℕ → ℕ} (hD : Rec.InRange k n D) (r : ℕ) (hr : r < D 0) :
    D (1 + k + r) < 4 ∧ D (1 + 2 * k + r) < 4 := by
  have hs : D 0 ≤ k := Rec.s_le hD
  have a := hD (1 + k + r) (by omega)
  have b := hD (1 + 2 * k + r) (by omega)
  unfold Rec.rad at a b
  rw [if_neg (by omega), if_neg (by omega)] at a b
  exact ⟨a, b⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma lmN_lt (a b : ℕ) : lmN a b < 4 := (letterMul (f4 a) (f4 b)).isLt
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma restrD_inRange (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : Rec.InRange k n D) (w : ℕ) :
    Rec.InRange k n (restrD k D w) :=
  compD_inRange hn hD _ _ _ (fun r hr => (letter_lt hD r hr).1) (fun r hr => (letter_lt hD r hr).2)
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
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma phN_lt (a b : ℕ) : phN a b < 4 := by
  unfold phN A1.phexp; split_ifs <;> norm_num
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma tab_lm (im : ℤ → ℤ) (hT : A1.Tab im) (a b : ℕ) (ha : a < 4) (hb : b < 4) :
    im (4 * (a : ℤ) + b + 4) = lmN a b := by
  have := (hT (f4 a) (f4 b)).1
  have e1 : ((f4 a : Fin 4) : ℕ) = a := Nat.mod_eq_of_lt ha
  have e2 : ((f4 b : Fin 4) : ℕ) = b := Nat.mod_eq_of_lt hb
  rw [e1, e2] at this
  rw [show 4 * (a : ℤ) + b + 4 = 4 + 4 * a + b by ring, this]; rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma tab_ph (im : ℤ → ℤ) (hT : A1.Tab im) (m a : ℕ) (hm : m < 4) (ha : a < 4) :
    im (4 * (m : ℤ) + a + 20) = phN m a := by
  have := (hT (f4 m) (f4 a)).2
  have e1 : ((f4 m : Fin 4) : ℕ) = m := Nat.mod_eq_of_lt hm
  have e2 : ((f4 a : Fin 4) : ℕ) = a := Nat.mod_eq_of_lt ha
  rw [e1, e2] at this
  rw [show 4 * (m : ℤ) + a + 20 = 20 + 4 * m + a by ring, this]; rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_len (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma getD_mem' {L : List ℕ} {i : ℕ} (h : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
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
open PB
theorem _root_.solution :
    ∀ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t : ℝ) (s : MState) (hU : UCtx k n p t s)
    (j : ℕ) (hj : j < Kc k n) (hidx : isIdxD k (Dseq k n j)) (h410 : s.core.ptrs 410 = recA k p j)
    (h431 : s.core.ptrs 431 = Dseq k n j 0),
    ∃ s' m, Exec2 (EPP k) s s' m ∧ m ≤ cEP k ∧ UCtx k n p t s' ∧
      s'.core.ptrs 410 = s.core.ptrs 410 ∧ s'.core.ptrs 411 = s.core.ptrs 411 ∧
      s'.core.ptrs 431 = s.core.ptrs 431 ∧ s'.core.ptrs 432 = 2 ^ (Dseq k n j 0) ∧
      (∀ u < 2 ^ (Dseq k n j 0), rdC s' (mbC k n p u) = EPm k n (exOf k n p s) (Dseq k n j) u ∧
        rdC s' (mbC k n p u + 2) = EPm k n (elOf k p s) (Dseq k n j) u) ∧
      (∀ w, (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → s'.core.mem w = s.core.mem w) ∧
      (∀ w, ¬ InZones k w → s'.intMem w = s.intMem w) ∧
      (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q) :=
  @LindbladStructLearn.Mach.M11.EPP_run
end LindbladStructLearn.Mach.M11
