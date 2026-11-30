-- Prove2me | solution 1 for LindbladStructLearn.Urs.Wt_Kf_diff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:21.492948+00:00
-- url     : https://prove2.me/submissions/57299ed2-491d-4707-9794-c296028aafa3

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Theorems.hex_61.hex_fa.Thm_LindbladStructLearn_Urs_Wt_Kf_bound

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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_empty (E : Finset α → ℂ) : urs E ∅ = 0 := by
  rw [urs, dif_neg (by simp)]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_unfold (E : Finset α → ℂ) (S : Finset α) (hS : S.Nonempty) :
    urs E S = E S - ∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V), urs E V * E (S \ V) := by
  rw [urs, dif_pos hS]
  congr 1
  exact Finset.sum_attach _ (fun V => urs E V * E (S \ V))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma Wt_congr (f g : Finset ι → ℂ) (C : Finset ι) (h : ∀ Y ⊆ C, f Y = g Y) :
    Wt f C = Wt g C := by
  unfold Wt
  exact Finset.sum_congr rfl fun Y hY => by rw [h Y (Finset.mem_powerset.1 hY)]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_differentiable (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) (b : ι) :
    Differentiable ℂ (fun z : ℂ => Ef T t (Function.update y b z) Y Q) := by
  let Lc := LinearMap.toContinuousLinearMap (LfL (n := n) Q)
  have hc : ∀ c : ι, Differentiable ℂ (fun z : ℂ => Function.update y b z c • Lt (T c)) := by
    intro c
    by_cases h : c = b
    · subst h
      simp only [Function.update_self]
      exact Differentiable.smul_const (differentiable_id : Differentiable ℂ (fun z : ℂ => z)) (Lt (T c))
    · simpa [Function.update_of_ne h] using differentiable_const (y c • Lt (T c))
  have hs : Differentiable ℂ (fun z : ℂ => ∑ c ∈ Y, Function.update y b z c • Lt (T c)) := by
    have := Differentiable.sum (u := Y) (A := fun c z => Function.update y b z c • Lt (T c))
      fun c _ => hc c
    rw [Finset.sum_fn] at this
    exact this
  have h1 : Differentiable ℂ (fun z : ℂ => (t : ℂ) • Lsum T (Function.update y b z) Y) := by
    unfold Lsum
    exact hs.const_smul (t : ℂ)
  intro z
  have h2 : DifferentiableAt ℂ NormedSpace.exp ((t : ℂ) • Lsum T (Function.update y b z) Y) :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt
  exact Lc.differentiableAt.comp z (h2.comp z (h1 z))
end LindbladStructLearn.Urs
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
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι] {α : Type*} [LinearOrder α]
theorem urs_diffF (E : ℂ → Finset α → ℂ) (S : Finset α)
    (h : ∀ U ⊆ S, Differentiable ℂ (fun z => E z U)) :
    Differentiable ℂ (fun z => urs (E z) S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · have e : (fun z => urs (E z) S) =
          fun z => E z S - ∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V),
            urs (E z) V * E z (S \ V) := by
        funext z; rw [urs_unfold _ S hS]
      rw [e]
      refine (h S subset_rfl).sub ?_
      refine Differentiable.fun_sum fun V hV => ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hV
      have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
      exact (ih V hss fun U hU => h U (hU.trans hV.1)).mul (h _ Finset.sdiff_subset)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp only [urs_empty]
      exact differentiable_const _
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma exp_two_thirds_le : Real.exp (2 / 3) ≤ 2 := by
  have h1 := Real.exp_one_lt_d9
  have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  by_contra hc
  push_neg at hc
  have : (2 : ℝ) ^ 3 < Real.exp (2 / 3) ^ 3 := by
    exact pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  rw [h3] at this
  nlinarith [Real.exp_pos 1]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Kf_congr (t : ℝ) (y y' : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n)
    (h : ∀ b ∈ Y, y b = y' b) : Kf T t y Y Q = Kf T t y' Y Q := by
  have e : Lsum T y Y = Lsum T y' Y := Finset.sum_congr rfl fun b hb => by rw [h b hb]
  unfold Kf Ef; rw [e]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Wt_Kf_congr (t : ℝ) (y y' : ι → ℂ) (Q : Pauli n × Pauli n) (C : Finset ι)
    (h : ∀ b ∈ C, y b = y' b) :
    Wt (fun Y => Kf T t y Y Q) C = Wt (fun Y => Kf T t y' Y Q) C :=
  Wt_congr _ _ C fun Y hY => Kf_congr T t y y' Y Q fun b hb => h b (hY hb)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Kf_differentiable (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) (b : ι) :
    Differentiable ℂ (fun z : ℂ => Kf T t (Function.update y b z) Y Q) :=
  urs_diffF (fun z U => Ef T t (Function.update y b z) Y (rpair U Q)) (pairSupport Q)
    fun U _ => Ef_differentiable T t y Y (rpair U Q) b
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Wt_Kf_differentiable (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) (C : Finset ι) (b : ι) :
    Differentiable ℂ (fun z : ℂ => Wt (fun Y => Kf T t (Function.update y b z) Y Q) C) := by
  unfold Wt
  exact Differentiable.fun_sum fun Y _ => (differentiable_const _).mul (Kf_differentiable T t y Y Q b)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs Metric
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma rfac_nonneg (t : ℝ) (ht : 0 ≤ t) (a : ℝ) (ha : 0 ≤ a) : 0 ≤ Real.exp (2 * t * a) - 1 := by
  have : 0 ≤ 2 * t * a := by positivity
  have := Real.add_one_le_exp (2 * t * a)
  linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs Metric
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Wt_Kf_lip (m : ℕ) (t : ℝ) (ht : 0 < t) (y : ι → ℂ) (hy : ∀ c, t * ‖y c‖ ≤ 1 / 16)
    (Q : Pauli n × Pauli n) (hQ : (pairSupport Q).card ≤ m) (C : Finset ι) (b : ι) (hb : b ∈ C)
    (u v : ℂ) (hu : t * ‖u‖ ≤ 1 / 16) (hv : t * ‖v‖ ≤ 1 / 16) :
    ‖Wt (fun Y => Kf T t (Function.update y b u) Y Q) C -
        Wt (fun Y => Kf T t (Function.update y b v) Y Q) C‖ ≤
      4 * t * uD m * uc m ^ C.card * (∏ c ∈ C.erase b, (Real.exp (2 * t * ‖y c‖) - 1)) *
        ‖u - v‖ := by
  set f : ℂ → ℂ := fun z => Wt (fun Y => Kf T t (Function.update y b z) Y Q) C with hf
  set P := ∏ c ∈ C.erase b, (Real.exp (2 * t * ‖y c‖) - 1) with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun c _ => rfac_nonneg t ht.le _ (norm_nonneg _)
  have hfd : Differentiable ℂ f := Wt_Kf_differentiable T t y Q C b
  set R : ℝ := 1 / (4 * t) with hR
  have hR0 : 0 < R := by positivity
  set s : Set ℂ := closedBall 0 (1 / (16 * t)) with hs
  have hmem : ∀ z : ℂ, t * ‖z‖ ≤ 1 / 16 → z ∈ s := by
    intro z hz
    rw [hs, mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity)]
    linarith
  have hbound : ∀ w ∈ s, ‖deriv f w‖ ≤ 4 * t * uD m * uc m ^ C.card * P := by
    intro w hw
    rw [hs, mem_closedBall, dist_zero_right] at hw
    have htw : t * ‖w‖ ≤ 1 / 16 := by
      have := mul_le_mul_of_nonneg_left hw ht.le
      rw [show t * (1 / (16 * t)) = 1 / 16 by field_simp] at this; exact this
    have hC : ∀ z ∈ sphere w R, ‖f z‖ ≤ uD m * uc m ^ C.card * P := by
      intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      have hz1 : ‖z‖ ≤ ‖w‖ + R := by
        have := norm_le_norm_add_norm_sub' z w
        linarith
      have htz : t * ‖z‖ ≤ 5 / 16 := by
        have h1 := mul_le_mul_of_nonneg_left hz1 ht.le
        have h2 : t * R = 1 / 4 := by rw [hR]; field_simp
        nlinarith
      have hy' : ∀ c, t * ‖Function.update y b z c‖ ≤ 1 / 3 := by
        intro c
        by_cases hcb : c = b
        · subst hcb; rw [Function.update_self]; linarith
        · rw [Function.update_of_ne hcb]; linarith [hy c]
      have h := Wt_Kf_bound T m t ht.le (Function.update y b z) hy' Q hQ C
      rw [← Finset.mul_prod_erase C _ hb, Function.update_self] at h
      have he : ∏ c ∈ C.erase b, (Real.exp (2 * t * ‖Function.update y b z c‖) - 1) = P := by
        rw [hP]
        refine Finset.prod_congr rfl fun c hc => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
      rw [he] at h
      have hz1' : Real.exp (2 * t * ‖z‖) - 1 ≤ 1 := by
        have h1 : 2 * t * ‖z‖ ≤ 2 / 3 := by linarith
        have := Real.exp_le_exp.2 h1
        linarith [exp_two_thirds_le]
      have hK : 0 ≤ uD m * uc m ^ C.card := mul_nonneg (uD_nonneg m) (pow_nonneg (by linarith [uc_ge_one m]) _)
      calc ‖f z‖ ≤ uD m * uc m ^ C.card * ((Real.exp (2 * t * ‖z‖) - 1) * P) := h
        _ ≤ uD m * uc m ^ C.card * (1 * P) := by
            apply mul_le_mul_of_nonneg_left _ hK
            exact mul_le_mul_of_nonneg_right hz1' hP0
        _ = uD m * uc m ^ C.card * P := by ring
    have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hfd.diffContOnCl hC
    calc ‖deriv f w‖ ≤ uD m * uc m ^ C.card * P / R := hd
      _ = 4 * t * uD m * uc m ^ C.card * P := by rw [hR]; field_simp
  have := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hfd z) hbound (convex_closedBall _ _)
    (hmem v hv) (hmem u hu)
  exact this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs Metric
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
theorem Wt_Kf_diff (m : ℕ) (t : ℝ) (ht : 0 < t) (x l : ι → ℂ) (hx : ∀ b, t * ‖x b‖ ≤ 1 / 16)
    (hl : ∀ b, t * ‖l b‖ ≤ 1 / 16) (Q : Pauli n × Pauli n) (hQ : (pairSupport Q).card ≤ m)
    (C : Finset ι) :
    ‖Wt (fun Y => Kf T t x Y Q) C - Wt (fun Y => Kf T t l Y Q) C‖ ≤
      4 * t * uD m * uc m ^ C.card * ∑ b ∈ C, ‖x b - l b‖ *
        ∏ c ∈ C.erase b, (Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1) := by
  set K := 4 * t * uD m * uc m ^ C.card with hK
  have hK0 : 0 ≤ K := by
    have := uD_nonneg m; have := uc_ge_one m; rw [hK]; positivity
  set M : ι → ℝ := fun c => Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1 with hM
  let z : Finset ι → ι → ℂ := fun A c => if c ∈ A then x c else l c
  have hz : ∀ A c, t * ‖z A c‖ ≤ 1 / 16 := by
    intro A c; simp only [z]; split_ifs; exacts [hx c, hl c]
  have hzM : ∀ A c, Real.exp (2 * t * ‖z A c‖) - 1 ≤ M c := by
    intro A c
    have : ‖z A c‖ ≤ ‖x c‖ + ‖l c‖ := by
      simp only [z]; split_ifs
      · linarith [norm_nonneg (l c)]
      · linarith [norm_nonneg (x c)]
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * t))
    simp only [hM]; linarith
  have key : ∀ A : Finset ι, A ⊆ C →
      ‖Wt (fun Y => Kf T t (z A) Y Q) C - Wt (fun Y => Kf T t l Y Q) C‖ ≤
        K * ∑ b ∈ A, ‖x b - l b‖ * ∏ c ∈ C.erase b, M c := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      have e : z ∅ = l := by funext c; simp [z]
      rw [e, sub_self, norm_zero, Finset.sum_empty, mul_zero]
    | insert a A ha ih =>
      intro hAC
      have haC : a ∈ C := hAC (Finset.mem_insert_self a A)
      have ih' := ih ((Finset.subset_insert a A).trans hAC)
      have e1 : z (insert a A) = Function.update (z A) a (x a) := by
        funext c; by_cases hca : c = a
        · subst hca; simp [z]
        · simp [z, hca, Function.update_of_ne hca]
      have e2 : z A = Function.update (z A) a (l a) := by
        funext c; by_cases hca : c = a
        · subst hca; simp [z, ha]
        · simp [Function.update_of_ne hca]
      have hlip := Wt_Kf_lip T m t ht (z A) (hz A) Q hQ C a haC (x a) (l a) (hx a) (hl a)
      rw [← e2, ← e1] at hlip
      have hprod : ∏ c ∈ C.erase a, (Real.exp (2 * t * ‖z A c‖) - 1) ≤ ∏ c ∈ C.erase a, M c :=
        Finset.prod_le_prod (fun c _ => rfac_nonneg t ht.le _ (norm_nonneg _)) fun c _ => hzM A c
      rw [Finset.sum_insert ha, mul_add]
      calc ‖Wt (fun Y => Kf T t (z (insert a A)) Y Q) C - Wt (fun Y => Kf T t l Y Q) C‖
          ≤ ‖Wt (fun Y => Kf T t (z (insert a A)) Y Q) C - Wt (fun Y => Kf T t (z A) Y Q) C‖ +
            ‖Wt (fun Y => Kf T t (z A) Y Q) C - Wt (fun Y => Kf T t l Y Q) C‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ K * (∏ c ∈ C.erase a, (Real.exp (2 * t * ‖z A c‖) - 1)) * ‖x a - l a‖ +
            K * ∑ b ∈ A, ‖x b - l b‖ * ∏ c ∈ C.erase b, M c := add_le_add hlip ih'
        _ ≤ K * (‖x a - l a‖ * ∏ c ∈ C.erase a, M c) +
            K * ∑ b ∈ A, ‖x b - l b‖ * ∏ c ∈ C.erase b, M c := by
            refine add_le_add ?_ le_rfl
            have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (norm_nonneg (x a - l a))) hK0
            calc K * (∏ c ∈ C.erase a, (Real.exp (2 * t * ‖z A c‖) - 1)) * ‖x a - l a‖
                = K * (‖x a - l a‖ * ∏ c ∈ C.erase a, (Real.exp (2 * t * ‖z A c‖) - 1)) := by ring
              _ ≤ _ := h1
  have h := key C subset_rfl
  have e : Wt (fun Y => Kf T t (z C) Y Q) C = Wt (fun Y => Kf T t x Y Q) C :=
    Wt_Kf_congr T t _ _ Q C fun b hb => by simp [z, hb]
  rw [e] at h
  exact h
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs Metric
theorem _root_.solution :
    ∀ {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n) (m : ℕ) (t : ℝ) (ht : 0 < t) (x l : ι → ℂ) (hx : ∀ b, t * ‖x b‖ ≤ 1 / 16)
    (hl : ∀ b, t * ‖l b‖ ≤ 1 / 16) (Q : Pauli n × Pauli n) (hQ : (pairSupport Q).card ≤ m)
    (C : Finset ι),
    ‖Wt (fun Y => Kf T t x Y Q) C - Wt (fun Y => Kf T t l Y Q) C‖ ≤
      4 * t * uD m * uc m ^ C.card * ∑ b ∈ C, ‖x b - l b‖ *
        ∏ c ∈ C.erase b, (Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1) :=
  @LindbladStructLearn.Urs.Wt_Kf_diff
end LindbladStructLearn.Urs
