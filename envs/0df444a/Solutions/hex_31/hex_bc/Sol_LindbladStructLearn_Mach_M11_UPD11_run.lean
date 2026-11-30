-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.UPD11_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:17:10.586602+00:00
-- url     : https://prove2.me/submissions/a12f0834-1418-4b10-b643-f1c9d6e8e113

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
import Theorems.hex_44.hex_df.Thm_LindbladStructLearn_Mach_M11_PASS2_run
import Theorems.hex_65.hex_d1.Thm_LindbladStructLearn_Mach_M11_PASS3_run
import Theorems.hex_3e.hex_3d.Thm_LindbladStructLearn_Mach_M11_PASS1_run
import Theorems.hex_bc.hex_f5.Thm_LindbladStructLearn_Mach_M11_PASS4_run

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
lemma oN_lt (k n : ℕ) (D : ℕ → ℕ) (hD : InRange k n D) : oN k n D < Kc k n := by
  rw [Kc_eq_oW]; exact oval_lt k n _ D hD
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.tick {k n : ℕ} {p : ℤ} {s0 s : MState} (h : EF k n p s0 s) : EF k n p s0 (Mach.tick s) :=
  ⟨h.ptrs, h.regs, h.int, h.mem⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma round_eq (x : ℂ) (τ : ℝ) (hτ0 : 0 ≤ τ) :
    roundVec τ (fun _ : Unit => x) () = if x.re * x.re + x.im * x.im - τ * τ ≤ 0 then 0 else x := by
  have hn : ‖x‖ ^ 2 = x.re * x.re + x.im * x.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h0 := norm_nonneg x
  unfold roundVec
  by_cases h : ‖x‖ ≤ τ
  · rw [if_pos h, if_pos (by nlinarith)]
  · push Not at h
    rw [if_neg (not_le.mpr h), if_neg (by nlinarith)]
end LindbladStructLearn.Mach.M11.PC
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
lemma oN_lt {D : ℕ → ℕ} (hD : Rec.InRange k n D) : oN k n D < Rec.Kc k n := by
  rw [Rec.Kc_eq_oW]; exact Rec.oval_lt k n _ D hD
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
lemma keepL_memE {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} (h : r ∈ keepL D keep) : r < D 0 := by
  unfold keepL at h; rw [List.mem_filter, List.mem_range] at h; exact h.1
end LindbladStructLearn.Mach.M11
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
lemma compD_lt (k n : ℕ) (hn : 1 ≤ n) (D : ℕ → ℕ) (hD : InRange k n D) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
    (hf1 : ∀ r < D 0, f1 r < 4) (hf2 : ∀ r < D 0, f2 r < 4) :
    ∀ i ≤ 3 * k, compD k D keep f1 f2 i < Rec.rad k n i := by
  intro i hi
  have hD0 : D 0 ≤ k := by have := hD 0 (by omega); simp [Rec.rad] at this; omega
  have hlen := keepL_len D keep
  unfold compD
  simp only
  by_cases h0 : i = 0
  · subst h0; simp [Rec.rad]; omega
  rw [if_neg h0]
  by_cases h1 : i ≤ k
  · rw [if_pos h1]
    have hr : Rec.rad k n i = n := by simp [Rec.rad, h0, h1]
    rw [hr]
    split_ifs with h2
    · have hm := keepL_memE (getD_mem' h2)
      have := hD (1 + (keepL D keep).getD (i - 1) 0) (by omega)
      have hr' : Rec.rad k n (1 + (keepL D keep).getD (i - 1) 0) = n := by
        simp only [Rec.rad]; rw [if_neg (by omega), if_pos (by omega)]
      rwa [hr'] at this
    · omega
  rw [if_neg h1]
  have hr : Rec.rad k n i = 4 := by simp [Rec.rad, h0, h1]
  rw [hr]
  by_cases h2 : i ≤ 2 * k
  · rw [if_pos h2]; split_ifs with h3
    · exact hf1 _ (keepL_memE (getD_mem' h3))
    · norm_num
  rw [if_neg h2]
  rw [if_pos (by omega)]; split_ifs with h3
  · exact hf2 _ (keepL_memE (getD_mem' h3))
  · norm_num
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma restrD_lt (k n : ℕ) (hn : 1 ≤ n) (D : ℕ → ℕ) (hD : InRange k n D) (u : ℕ) :
    ∀ i ≤ 3 * k, restrD k D u i < Rec.rad k n i := by
  have hD0 : D 0 ≤ k := by have := hD 0 (by omega); simp [Rec.rad] at this; omega
  refine compD_lt k n hn D hD _ _ _ (fun r hr => ?_) (fun r hr => ?_)
  · have := hD (1 + k + r) (by omega)
    have hr' : Rec.rad k n (1 + k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rwa [hr'] at this
  · have := hD (1 + 2 * k + r) (by omega)
    have hr' : Rec.rad k n (1 + 2 * k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rwa [hr'] at this
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma lmN_ltE (a b : ℕ) : lmN a b < 4 := by unfold lmN; exact Fin.isLt _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tpD_lt (k n : ℕ) (R : ℕ → ℕ) (hR : ∀ i ≤ 3 * k, R i < Rec.rad k n i) (c : ℕ) :
    ∀ i ≤ 3 * k, tpD k R c i < Rec.rad k n i := by
  intro i hi
  unfold tpD
  by_cases h0 : i = 0
  · subst h0; simpa using hR 0 (by omega)
  rw [if_neg h0]
  by_cases h1 : i ≤ k
  · rw [if_pos h1]; exact hR i hi
  rw [if_neg h1]
  have hr : Rec.rad k n i = 4 := by simp [Rec.rad, h0, h1]
  rw [hr]
  by_cases h2 : i ≤ 2 * k
  · rw [if_pos h2]; split_ifs
    · exact Nat.mod_lt _ (by norm_num)
    · norm_num
  rw [if_neg h2, if_pos (by omega)]; split_ifs
  · exact lmN_ltE _ _
  · norm_num
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma oN_lt (k n : ℕ) (D : ℕ → ℕ) (h : ∀ i ≤ 3 * k, D i < Rec.rad k n i) : oN k n D < Kc k n := by
  unfold oN; rw [Kc_eq_oW]; exact oval_lt k n (3 * k) D h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EPm_congr (k n : ℕ) (hn : 1 ≤ n) (D : ℕ → ℕ) (hD : InRange k n D) (e e' : ℕ → ℂ)
    (h : ∀ b < Kc k n, e b = e' b) : EPm k n e D = EPm k n e' D := by
  funext u
  unfold EPm
  have hR := restrD_lt k n hn D hD u
  by_cases hu : u = 0
  · simp [hu]
  rw [if_neg hu, if_neg hu]
  split_ifs
  · congr 1
    exact Finset.sum_congr rfl fun c _ => by rw [h _ (oN_lt k n _ (tpD_lt k n _ hR c))]
  · rw [h _ (oN_lt k n _ hR)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma Zspec_congr (k n : ℕ) (hn : 1 ≤ n) (t τ : ℝ) (D : ℕ → ℕ) (hD : InRange k n D) (ex ex' el el' : ℕ → ℂ)
    (hx : ∀ b < Kc k n, ex b = ex' b) (hl : ∀ b < Kc k n, el b = el' b) :
    Zspec k n t τ ex el D = Zspec k n t τ ex' el' D := by
  unfold Zspec; rw [EPm_congr k n hn D hD ex ex' hx, EPm_congr k n hn D hD el el' hl]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma Wspec_congr (k n : ℕ) (Z Z' : ℕ → ℂ) (h : ∀ b < Kc k n, Z b = Z' b) (j : ℕ) :
    Wspec k n Z j = Wspec k n Z' j := by
  unfold Wspec
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [h b (Finset.mem_range.1 hb)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma round_eq (ρ : ℝ) (hρ : 0 ≤ ρ) (a c : ℝ) :
    roundVec ρ (fun _ : Unit => (⟨a, c⟩ : ℂ)) () =
      ⟨if a * a + c * c - ρ * ρ ≤ 0 then 0 else a, if a * a + c * c - ρ * ρ ≤ 0 then 0 else c⟩ := by
  unfold roundVec
  have hn : ‖(⟨a, c⟩ : ℂ)‖ ≤ ρ ↔ a * a + c * c - ρ * ρ ≤ 0 := by
    have h1 : ‖(⟨a, c⟩ : ℂ)‖ ^ 2 = a * a + c * c := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hρ two_ne_zero, h1]
    constructor <;> intro h <;> nlinarith
  by_cases h : a * a + c * c - ρ * ρ ≤ 0
  · rw [if_pos (hn.2 h), if_pos h, if_pos h]; rfl
  · rw [if_neg (fun h' => h (hn.1 h')), if_neg h, if_neg h]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma SETUP_run (k n : ℕ) (R : MState) (p : ℤ) (t : ℝ)
    (h0 : R.core.ptrs 0 = n) (h10 : R.core.ptrs 10 = 0) (h11 : R.core.ptrs 11 = 1) (h12 : R.core.ptrs 12 = p)
    (h14 : R.core.ptrs 14 = Kc k n) (h18 : R.core.ptrs 18 = 3 * k + 3) (h43 : R.core.ptrs 43 = 3)
    (h45 : R.core.ptrs 45 = 2) (h46 : R.core.ptrs 46 = k) (h47 : R.core.ptrs 47 = 4)
    (htab : A1.Tab R.intMem) (hrec : RecMem n k R.intMem p) (hp : 36 ≤ p)
    (hDn : R.intMem (-2) = Dn k n p) (hRm : R.intMem (-3) = n + k + 6) (htabs : TabsOK k n R.intMem)
    (ht : R.core.mem 1 = t) :
    Runs SETUP R (fun u => UCtx k n p t u ∧ u.intMem = R.intMem ∧ u.core.mem = R.core.mem ∧
      u.output = R.output ∧ u.durations = R.durations ∧
      (∀ q < 400, u.core.ptrs q = R.core.ptrs q) ∧ (∀ q < 400, u.core.regs q = R.core.regs q)) 13 := by
  refine Runs.of_fin (by simp [SETUP, B.sq, Stmt2.NoLoop, Plain])
    ?_ ((Stmt2.steps_le_msteps _ _).trans (by simp [SETUP, B.sq, Stmt2.msteps]))
  simp only [SETUP, B.sq, Stmt2.fin, ps, ild, pad, psb, pcp, pde, rld, rcn, ains_pset, ains_iload, ains_padd,
    ains_psub, ains_pcopy, ains_pdec, ains_load, ains_const]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htab, hrec, htabs, hp⟩,
    ?_, ?_, ?_, ?_, fun q hq => ?_, fun q hq => ?_⟩
  all_goals simp [Function.update_apply, h0, h10, h11, h12, h14, h18, h43, h45, h46, h47, hDn, hRm, ht]
  all_goals first | ring1 | (split_ifs <;> first | rfl | omega) | skip
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma CTRL_run (s : MState) (j T : ℤ) (τ ρ : ℝ) (hj : s.intMem (-1) = j) (hT : s.intMem 1 = T)
    (hτ : s.core.mem (-2) = τ) (hρ : s.core.mem (-3) = ρ) :
    Runs CTRL s (fun u => u.core.ptrs 615 = T ∧ u.core.ptrs 613 = j + 1 ∧
      u.intMem = Function.update s.intMem (-1) (j + 1) ∧
      u.core.mem = Function.update (Function.update s.core.mem (-2) (τ * (1 / 2))) (-3) (ρ * (1 / 2)) ∧
      u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q < 400, u.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, u.core.regs q = s.core.regs q)) 15 := by
  refine Runs.of_fin (by simp [CTRL, B.sq, Stmt2.NoLoop, Plain])
    ?_ ((Stmt2.steps_le_msteps _ _).trans (by simp [CTRL, B.sq, Stmt2.msteps]))
  simp only [CTRL, B.sq, Stmt2.fin, ps, ild, pin, ist, rld, rst, rcn, rmu, ains_pset, ains_iload, ains_pinc,
    ains_istore, ains_load, ains_store, ains_const, ains_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, fun q hq => ?_⟩
  all_goals simp [Function.update_apply, hj, hT, hτ, hρ]
  all_goals first | (split_ifs <;> first | rfl | omega) | skip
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
lemma recA_ltK (k n : ℕ) (p : ℤ) {j : ℕ} (h : j < Kc k n) : recA k p j + (3 * k + 3) ≤ recA k p (Kc k n) :=
  recA_gap k p h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma recA_ne (k : ℕ) (p : ℤ) (hk : 1 ≤ k) {j j' : ℕ} (a b : ℤ) (ha0 : 0 ≤ a) (ha : a ≤ 3 * k + 2)
    (hb0 : 0 ≤ b) (hb : b ≤ 3 * k + 2) (h : j = j' → a ≠ b) : recA k p j + a ≠ recA k p j' + b := by
  rcases lt_trichotomy j j' with hl | rfl | hl
  · have := recA_gap k p hl; omega
  · exact fun e => h rfl (by omega)
  · have := recA_gap k p hl; omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma xfinal (idx : Prop) [Decidable idx] (b0 b1 w0 w1 ρ : ℝ) (hρ : 0 ≤ ρ) :
    (⟨(x4 idx (b0 - w0) (b1 - w1) ρ).1, (x4 idx (b0 - w0) (b1 - w1) ρ).2⟩ : ℂ) =
      if idx then roundVec ρ (fun _ : Unit => (⟨b0, b1⟩ : ℂ) - ⟨w0, w1⟩) () else 0 := by
  have e : (⟨b0, b1⟩ : ℂ) - ⟨w0, w1⟩ = ⟨b0 - w0, b1 - w1⟩ := Complex.ext (by simp) (by simp)
  by_cases h : idx
  · simp only [x4, if_pos h]; rw [e, round_eq ρ hρ]
  · simp only [x4, if_neg h]; exact Complex.ext (by simp) (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
set_option maxHeartbeats 1000000 in
theorem UPD11_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (R : MState) (p : ℤ) (t τ ρ : ℝ) (j T : ℤ)
    (h0 : R.core.ptrs 0 = n) (h10 : R.core.ptrs 10 = 0) (h11 : R.core.ptrs 11 = 1) (h12 : R.core.ptrs 12 = p)
    (h14 : R.core.ptrs 14 = Kc k n) (h18 : R.core.ptrs 18 = 3 * k + 3) (h43 : R.core.ptrs 43 = 3)
    (h45 : R.core.ptrs 45 = 2) (h46 : R.core.ptrs 46 = k) (h47 : R.core.ptrs 47 = 4)
    (htab : A1.Tab R.intMem) (hrec : RecMem n k R.intMem p) (hp : 36 ≤ p)
    (hDn : R.intMem (-2) = Dn k n p) (hRm : R.intMem (-3) = n + k + 6) (htabs : TabsOK k n R.intMem)
    (hj : R.intMem (-1) = j) (hT : R.intMem 1 = T)
    (ht : R.core.mem 1 = t) (hτ : R.core.mem (-2) = τ) (hρ : R.core.mem (-3) = ρ) (hτ0 : 0 ≤ τ)
    (hρ0 : 0 ≤ ρ) :
    ∃ u m, Exec2 (UPD11 k) R u m ∧ m ≤ updCost11 k (Kc k n) ∧
      u.core.ptrs 615 = T ∧ u.core.ptrs 613 = j + 1 ∧ u.intMem (-1) = j + 1 ∧
      u.core.mem (-2) = τ * (1 / 2) ∧ u.core.mem (-3) = ρ * (1 / 2) ∧
      (∀ jr < Kc k n, rdC u (bkC k n p jr) = xNew k n t τ ρ R p jr ∧
        rdC u (recA k p jr + 3 * k + 1) = xNew k n t τ ρ R p jr) ∧
      (∀ w, w ≤ p → (∀ jr < Kc k n, w ≠ bkC k n p jr ∧ w ≠ bkC k n p jr + 1) →
        (∀ jr < Kc k n, ∀ i : ℕ, i < 6 → w ≠ scC k n p jr + i) →
        (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → w ≠ -2 → w ≠ -3 →
        u.core.mem w = R.core.mem w) ∧
      (∀ jr < Kc k n, u.core.mem (recA k p jr + 1) = R.core.mem (recA k p jr + 1) ∧
        u.core.mem (recA k p jr + 2) = R.core.mem (recA k p jr + 2)) ∧
      (∀ w, ¬ InZones k w → w ≠ -1 → u.intMem w = R.intMem w) ∧
      (∀ q < 400, u.core.ptrs q = R.core.ptrs q) ∧ (∀ q < 400, u.core.regs q = R.core.regs q) := by
  classical
  have F : ∀ j < Kc k n, recA k p j + (3 * k + 3) ≤ recA k p (Kc k n) ∧ p + 1 ≤ recA k p j :=
    fun j hj => ⟨recA_ltK k n p hj, recA_geE k p j⟩
  have hDd : Dn k n p = recA k p (Kc k n) + 100 := rfl
  have hK0 := recA_geE k p (Kc k n)
  obtain ⟨s0, m0, e0, hm0, U0, i0, mem0, o0, d0, p0, r0⟩ :=
    SETUP_run k n R p t h0 h10 h11 h12 h14 h18 h43 h45 h46 h47 htab hrec hp hDn hRm htabs ht
  obtain ⟨s1, m1, e1, hm1, U1, i1, o1, d1, p1, r1, sc1, fr1⟩ := PASS1_run k n hk p t s0 U0
  
  have scR : ∀ w, (∀ jr < Kc k n, ∀ i : ℕ, i < 6 → w ≠ scC k n p jr + i) →
      ∀ jr < Kc k n, w ≠ scC k n p jr ∧ w ≠ scC k n p jr + 1 ∧ w ≠ scC k n p jr + 4 ∧ w ≠ scC k n p jr + 5 :=
    fun w hw jr hjr => ⟨by simpa using hw jr hjr 0 (by norm_num), by simpa using hw jr hjr 1 (by norm_num),
      by simpa using hw jr hjr 4 (by norm_num), by simpa using hw jr hjr 5 (by norm_num)⟩
  have hτ1 : s1.core.mem (-2) = τ := by
    rw [fr1 _ fun jr hjr => ?_, mem0, hτ]
    have := F jr hjr; refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold scC; omega)
  obtain ⟨s2, m2, e2, hm2, U2, z2, fr2, if2, p2, r2⟩ := PASS2_run k n hk hn p t τ s1 U1 hτ1 hτ0
  have hW0 : ∀ jr < Kc k n, rdC s2 (scC k n p jr + 4) = 0 := by
    intro jr hjr
    have hA := F jr hjr
    have n1 : ∀ c : ℤ, 4 ≤ c → c ≤ 5 → (∀ j' < Kc k n, scC k n p jr + c ≠ scC k n p j' + 2 ∧
        scC k n p jr + c ≠ scC k n p j' + 3) := fun c h1 h2 j' hj' => by
      unfold scC
      exact ⟨fun e => recA_ne k p hk (j := jr) (j' := j') c 2 (by omega) (by omega) (by omega) (by omega)
          (fun _ => by omega) (by omega),
        fun e => recA_ne k p hk (j := jr) (j' := j') c 3 (by omega) (by omega) (by omega) (by omega)
          (fun _ => by omega) (by omega)⟩
    have n2 : ∀ c : ℤ, 4 ≤ c → c ≤ 5 → (∀ u < 2 ^ k, ∀ i < 8, scC k n p jr + c ≠ mbC k n p u + i) :=
      fun c h1 h2 u hu i hi => by unfold scC mbC; omega
    unfold rdC
    rw [fr2 _ (n1 4 le_rfl (by norm_num)) (n2 4 le_rfl (by norm_num)),
      show scC k n p jr + 4 + 1 = scC k n p jr + 5 by ring,
      fr2 _ (n1 5 (by norm_num) le_rfl) (n2 5 (by norm_num) le_rfl), (sc1 jr hjr).2.2.1, (sc1 jr hjr).2.2.2]
    rfl
  obtain ⟨s3, m3, e3, hm3, U3, w3, fr3, if3, p3, r3⟩ := PASS3_run k n hk hn p t s2 U2 hW0
  obtain ⟨s4, m4, e4, hm4, U4, i4, o4, d4, p4, r4, xv4, fr4⟩ := PASS4_run k n hk hn p t s3 U3
  
  have ch3 : ∀ w, (∀ jr < Kc k n, ∀ i : ℕ, i < 6 → w ≠ scC k n p jr + i) →
      (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → s3.core.mem w = R.core.mem w := by
    intro w hs hm
    have := scR w hs
    rw [fr3 w fun jr hjr => ⟨(this jr hjr).2.2.1, (this jr hjr).2.2.2⟩,
      fr2 w (fun jr hjr => ⟨by simpa using hs jr hjr 2 (by norm_num), by simpa using hs jr hjr 3 (by norm_num)⟩) hm,
      fr1 w this, mem0]
  have ch4 : ∀ w, w ≤ p → (∀ jr < Kc k n, w ≠ bkC k n p jr ∧ w ≠ bkC k n p jr + 1) →
      (∀ jr < Kc k n, ∀ i : ℕ, i < 6 → w ≠ scC k n p jr + i) →
      (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → s4.core.mem w = R.core.mem w := by
    intro w hw hb hs hm
    rw [fr4 w fun jr hjr => ⟨(hb jr hjr).1, (hb jr hjr).2, by have := F jr hjr; omega, by have := F jr hjr; omega⟩,
      ch3 w hs hm]
  
  have lowS : ∀ w : ℤ, -3 ≤ w → w ≤ -2 → (∀ jr < Kc k n, w ≠ bkC k n p jr ∧ w ≠ bkC k n p jr + 1) ∧
      (∀ jr < Kc k n, ∀ i : ℕ, i < 6 → w ≠ scC k n p jr + i) ∧ (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) :=
    fun w h1 h2 => ⟨fun jr hjr => by have := F jr hjr; unfold bkC; omega,
      fun jr hjr i hi => by have := F jr hjr; unfold scC; omega, fun u hu i hi => by unfold mbC; omega⟩
  have hτ4 : s4.core.mem (-2) = τ := by
    obtain ⟨a, b, c⟩ := lowS (-2) (by norm_num) le_rfl
    rw [ch4 _ (by omega) a b c, hτ]
  have hρ4 : s4.core.mem (-3) = ρ := by
    obtain ⟨a, b, c⟩ := lowS (-3) le_rfl (by norm_num)
    rw [ch4 _ (by omega) a b c, hρ]
  have nz1 : ¬ InZones k (-1) := fun h => by have := h.2; norm_num at this
  have nz2 : ¬ InZones k 1 := fun h => by have := h.2; norm_num at this
  have hj4 : s4.intMem (-1) = j := by rw [i4, if3 _ nz1, if2 _ nz1, i1, i0, hj]
  have hT4 : s4.intMem 1 = T := by rw [i4, if3 _ nz2, if2 _ nz2, i1, i0, hT]
  obtain ⟨u, m5, e5, hm5, c615, c613, cint, cmem, co, cd, cp, cr⟩ := CTRL_run s4 j T τ ρ hj4 hT4 hτ4 hρ4
  
  have hval : ∀ jr < Kc k n, (⟨(Xv k n p s3 jr).1, (Xv k n p s3 jr).2⟩ : ℂ) = xNew k n t τ ρ R p jr := by
    intro jr hjr
    have hA := F jr hjr
    have hx : ∀ b < Kc k n, exOf k n p s1 b = (t : ℂ) * rdC R (recA k p b + 3 * k + 1) + elOf k p R b := by
      intro b hb
      obtain ⟨a1, a2, -, -⟩ := sc1 b hb
      unfold exOf elOf rdC
      rw [a1, a2, mem0, show recA k p b + 3 * k + 1 + 1 = recA k p b + 3 * k + 2 by ring,
        show recA k p b + 1 + 1 = recA k p b + 2 by ring]
      apply Complex.ext <;> simp
    have hl : ∀ b < Kc k n, elOf k p s1 b = elOf k p R b := by
      intro b hb
      have hB := F b hb
      unfold elOf rdC
      rw [fr1 _ fun j' hj' => ?_, fr1 _ fun j' hj' => ?_, mem0]
      · have := F j' hj'; refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold scC; omega)
      · have := F j' hj'; refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold scC; omega)
    have Wv : Wspec k n (fun b => Zspec k n t τ (fun b => (t : ℂ) * rdC R (recA k p b + 3 * k + 1) + elOf k p R b)
        (elOf k p R) (Dseq k n b)) jr = rdC s3 (scC k n p jr + 4) := by
      rw [w3 jr hjr]
      refine Wspec_congr k n _ _ (fun b hb => ?_) jr
      rw [z2 b hb]
      exact (Zspec_congr k n hn t τ _ (Dseq_inRange k n hn b) _ _ _ _ hx hl).symm
    have bkS : ∀ c : ℤ, 0 ≤ c → c ≤ 1 → (∀ jr' < Kc k n, ∀ i : ℕ, i < 6 → bkC k n p jr + c ≠ scC k n p jr' + i) ∧
        (∀ u < 2 ^ k, ∀ i < 8, bkC k n p jr + c ≠ mbC k n p u + i) :=
      fun c h1 h2 => ⟨fun jr' hjr' i hi => by have := F jr' hjr'; unfold bkC scC; omega,
        fun u hu i hi => by unfold bkC mbC; omega⟩
    have hb0 : s3.core.mem (bkC k n p jr) = R.core.mem (bkC k n p jr) := by
      have := bkS 0 le_rfl (by norm_num); simp only [add_zero] at this; exact ch3 _ this.1 this.2
    have hb1 : s3.core.mem (bkC k n p jr + 1) = R.core.mem (bkC k n p jr + 1) :=
      ch3 _ (bkS 1 (by norm_num) le_rfl).1 (bkS 1 (by norm_num) le_rfl).2
    have hr3 : s3.core.mem (-3) = ρ := by
      obtain ⟨-, b, c⟩ := lowS (-3) le_rfl (by norm_num)
      rw [ch3 _ b c, hρ]
    dsimp only [xNew]
    rw [Wv]
    unfold Xv
    rw [hb0, hb1, hr3]
    exact xfinal _ _ _ _ _ _ hρ0
  
  refine ⟨u, m0 + (m1 + (m2 + (m3 + (m4 + m5)))), Exec2.seq e0 (Exec2.seq e1 (Exec2.seq e2 (Exec2.seq e3
    (Exec2.seq e4 e5)))), ?_, c615, c613, ?_, ?_, ?_, fun jr hjr => ?_, fun w hw hb hs hm h2 h3 => ?_,
    fun jr hjr => ?_, fun w hw h1 => ?_, fun q hq => ?_, fun q hq => ?_⟩
  ·
    have h8 : 1 ≤ 8 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hA : 8 * k + 83 ≤ 60000 * ((k + 1) ^ 2 * 8 ^ (k + 1)) := by nlinarith
    have hB : Kc k n * (8 * k + 83) + 36 ≤ 60000 * ((k + 1) ^ 2 * 8 ^ (k + 1)) * (Kc k n + 1) := by
      nlinarith
    unfold updCost11
    unfold cP2 at hm2
    unfold cP3 at hm3
    nlinarith
  · rw [cint]; simp
  · rw [cmem, Function.update_of_ne (by norm_num), Function.update_self]
  · rw [cmem, Function.update_self]
  · have hA := F jr hjr
    obtain ⟨a1, a2, a3, a4⟩ := xv4 jr hjr
    have nb : ∀ c : ℤ, 0 ≤ c → c ≤ 1 → bkC k n p jr + c ≠ -2 ∧ bkC k n p jr + c ≠ -3 :=
      fun c h1 h2 => by unfold bkC; omega
    have nv : ∀ c : ℤ, 1 ≤ c → c ≤ 2 → recA k p jr + 3 * k + c ≠ -2 ∧ recA k p jr + 3 * k + c ≠ -3 :=
      fun c h1 h2 => by omega
    refine ⟨?_, ?_⟩
    · rw [← hval jr hjr]
      unfold rdC
      rw [cmem, Function.update_of_ne (by simpa using (nb 0 le_rfl (by norm_num)).2),
        Function.update_of_ne (by simpa using (nb 0 le_rfl (by norm_num)).1),
        Function.update_of_ne (nb 1 (by norm_num) le_rfl).2, Function.update_of_ne (nb 1 (by norm_num) le_rfl).1,
        a1, a2]
    · rw [← hval jr hjr]
      unfold rdC
      rw [show recA k p jr + 3 * k + 1 + 1 = recA k p jr + 3 * k + 2 by ring, cmem,
        Function.update_of_ne (nv 1 le_rfl (by norm_num)).2, Function.update_of_ne (nv 1 le_rfl (by norm_num)).1,
        Function.update_of_ne (nv 2 (by norm_num) le_rfl).2, Function.update_of_ne (nv 2 (by norm_num) le_rfl).1,
        a3, a4]
  · rw [cmem, Function.update_of_ne h3, Function.update_of_ne h2, ch4 w hw hb hs hm]
  · have hA := F jr hjr
    have e : ∀ c : ℤ, 1 ≤ c → c ≤ 2 → u.core.mem (recA k p jr + c) = R.core.mem (recA k p jr + c) := by
      intro c h1 h2
      rw [cmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        fr4 _ fun j' hj' => ?_, ch3 _ (fun j' hj' i hi => ?_) (fun v hv i hi => ?_)]
      · have := F j' hj'; unfold scC; omega
      · unfold mbC; omega
      · have := F j' hj'
        exact ⟨by unfold bkC; omega, by unfold bkC; omega,
          fun h => recA_ne k p hk (j := jr) (j' := j') c (3 * k + 1) (by omega) (by omega) (by omega) (by omega)
            (fun _ => by omega) (by rw [h]; ring),
          fun h => recA_ne k p hk (j := jr) (j' := j') c (3 * k + 2) (by omega) (by omega) (by omega) (by omega)
            (fun _ => by omega) (by rw [h]; ring)⟩
    exact ⟨e 1 le_rfl (by norm_num), e 2 (by norm_num) le_rfl⟩
  · rw [cint, Function.update_of_ne h1, i4, if3 w hw, if2 w hw, i1, i0]
  · rw [cp q hq, p4 q hq, p3 q hq, p2 q hq, p1 q hq, p0 q hq]
  · rw [cr q hq, r4 q hq, r3 q hq, r2 q hq, r1 q hq, r0 q hq]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m3 (k : ℕ) : (t3 k).length = (PRE11b k).len := Stmt2.comp_length _ _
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
    ∀ (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (R : MState) (p : ℤ) (t τ ρ : ℝ) (j T : ℤ)
    (h0 : R.core.ptrs 0 = n) (h10 : R.core.ptrs 10 = 0) (h11 : R.core.ptrs 11 = 1) (h12 : R.core.ptrs 12 = p)
    (h14 : R.core.ptrs 14 = Kc k n) (h18 : R.core.ptrs 18 = 3 * k + 3) (h43 : R.core.ptrs 43 = 3)
    (h45 : R.core.ptrs 45 = 2) (h46 : R.core.ptrs 46 = k) (h47 : R.core.ptrs 47 = 4)
    (htab : A1.Tab R.intMem) (hrec : RecMem n k R.intMem p) (hp : 36 ≤ p)
    (hDn : R.intMem (-2) = Dn k n p) (hRm : R.intMem (-3) = n + k + 6) (htabs : TabsOK k n R.intMem)
    (hj : R.intMem (-1) = j) (hT : R.intMem 1 = T)
    (ht : R.core.mem 1 = t) (hτ : R.core.mem (-2) = τ) (hρ : R.core.mem (-3) = ρ) (hτ0 : 0 ≤ τ)
    (hρ0 : 0 ≤ ρ),
    ∃ u m, Exec2 (UPD11 k) R u m ∧ m ≤ updCost11 k (Kc k n) ∧
      u.core.ptrs 615 = T ∧ u.core.ptrs 613 = j + 1 ∧ u.intMem (-1) = j + 1 ∧
      u.core.mem (-2) = τ * (1 / 2) ∧ u.core.mem (-3) = ρ * (1 / 2) ∧
      (∀ jr < Kc k n, rdC u (bkC k n p jr) = xNew k n t τ ρ R p jr ∧
        rdC u (recA k p jr + 3 * k + 1) = xNew k n t τ ρ R p jr) ∧
      (∀ w, w ≤ p → (∀ jr < Kc k n, w ≠ bkC k n p jr ∧ w ≠ bkC k n p jr + 1) →
        (∀ jr < Kc k n, ∀ i : ℕ, i < 6 → w ≠ scC k n p jr + i) →
        (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → w ≠ -2 → w ≠ -3 →
        u.core.mem w = R.core.mem w) ∧
      (∀ jr < Kc k n, u.core.mem (recA k p jr + 1) = R.core.mem (recA k p jr + 1) ∧
        u.core.mem (recA k p jr + 2) = R.core.mem (recA k p jr + 2)) ∧
      (∀ w, ¬ InZones k w → w ≠ -1 → u.intMem w = R.intMem w) ∧
      (∀ q < 400, u.core.ptrs q = R.core.ptrs q) ∧ (∀ q < 400, u.core.regs q = R.core.regs q) :=
  @LindbladStructLearn.Mach.M11.UPD11_run
end LindbladStructLearn.Mach.M11
