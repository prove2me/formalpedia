-- Prove2me | solution 1 for ExponentialCoupling.triangular_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T09:18:58.65396+00:00
-- url     : https://prove2.me/submissions/92f8a54f-0d91-43a8-8afe-c1f0f19c9bd9

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace ZilberOne
open Complex Metric

private lemma estimate (M R t b : ℝ) (hM : 0 < M) (hR : 0 < R)
    (ht : t ≤ 2*R) (hb : 0 ≤ b) :
    2*M*t/(4*R-t) + b*(4*R+t)/(4*R-t) ≤ 2*M+3*b := by
  rw [← add_div, div_le_iff₀ (by linarith : 0 < 4*R-t)]
  nlinarith [mul_le_mul_of_nonneg_left ht hM.le, mul_le_mul_of_nonneg_left ht hb]

lemma deriv_constant {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {A : ℝ} (ha : 0 < A) (hb : ∀ z, (g z).re ≤ A*(‖z‖+1)) (x y : ℂ) :
    deriv g x = deriv g y := by
  apply hg.deriv.apply_eq_apply_of_bounded
  rw [isBounded_iff_forall_norm_le]
  refine ⟨10*A+3*‖g 0‖, ?_⟩
  rintro _ ⟨c,rfl⟩
  let R := ‖c‖+1
  have hr : 1 ≤ R := by unfold R; simp
  have hp : 0 < R := by linarith
  let M := A*(4*R+1)
  have hm : 0 < M := by unfold M; positivity
  have hf : Set.MapsTo g (ball 0 (4*R)) {w | w.re ≤ M} := by
    intro w hw
    exact (hb w).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mem_ball_zero_iff.mp hw).le _) ha.le)
  have hs (z : ℂ) (hz : z ∈ sphere c R) : ‖g z‖ ≤ 2*M+3*‖g 0‖ := by
    have h := mem_sphere_iff_norm.mp hz
    have ht : ‖z‖ ≤ 2*R := by
      have h' := norm_add_le (z-c) c
      rw [sub_add_cancel,h] at h'
      unfold R at *
      linarith
    exact (borelCaratheodory hm hg.differentiableOn hf (by positivity)
      (mem_ball_zero_iff.mpr (by linarith : ‖z‖ < 4*R))).trans
      (estimate M R _ _ hm hp ht (norm_nonneg _))
  apply (norm_deriv_le_of_forall_mem_sphere_norm_le hp hg.diffContOnCl hs).trans
  rw [div_le_iff₀ hp]
  unfold M
  nlinarith [mul_le_mul_of_nonneg_left hr ha.le,
    mul_le_mul_of_nonneg_left hr (norm_nonneg (g 0))]

theorem symmetric {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : ∀ z, f z ≠ 0)
    {A : ℝ} (ha : 0 < A) (hb : ∀ z, ‖f z‖ ≤ Real.exp (A*(‖z‖+1))) (z : ℂ) :
    f z * f (-z) = f 0 * f 0 := by
  obtain ⟨g,hg0,hg⟩ := (hf.deriv.div hf hn).isExactOn_univ.with_val_at 0 (log (f 0))
  have hd (w : ℂ) : HasDerivAt g (deriv f w / f w) w := hg w trivial
  have hg' : Differentiable ℂ g := fun w => (hd w).differentiableAt
  have hz (w : ℂ) : HasDerivAt (fun t => f t * exp (-g t)) 0 w := by
    have h := (hf w).hasDerivAt.mul (hd w).neg.cexp
    have heq : deriv f w * exp (-g w) + f w * (exp (-g w) * -(deriv f w / f w)) = 0 := by
      field_simp [hn w]; ring
    rw [Pi.neg_apply, heq] at h
    exact h
  have he (w : ℂ) : exp (g w) = f w := by
    have h := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
      (fun t => (hz t).deriv) w 0
    simp only [hg0, exp_neg, exp_log (hn 0), mul_inv_cancel₀ (hn 0)] at h
    exact ((mul_inv_eq_one₀ (exp_ne_zero _)).mp h).symm
  have bound (w : ℂ) : (g w).re ≤ A*(‖w‖+1) := by
    rw [← Real.exp_le_exp, ← norm_exp, he]
    exact hb w
  have hc (w : ℂ) : HasDerivAt (fun t => g t + g (-t)) 0 w := by
    have h := (hg' w).hasDerivAt.add ((hg' (-w)).hasDerivAt.comp w (hasDerivAt_id' w).neg)
    simp only [deriv_constant hg' ha bound (-w) w, mul_neg, mul_one, add_neg_cancel] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt)
    (fun t => (hc t).deriv) z 0
  simpa only [exp_add, he, neg_zero] using congrArg exp h
end ZilberOne

noncomputable section
namespace ZilberOne
open MvPolynomial
abbrev S := Fin 1 ⊕ Fin 1
abbrev B := MvPolynomial S ℂ
def pt (x y : ℂ) : S → ℂ := Sum.elim (fun _ => x) (fun _ => y)
def graph (P : B) (z : ℂ) := eval (pt z (Complex.exp z)) P

lemma growth (P : B) : Differentiable ℂ (graph P) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ z, ‖graph P z‖ ≤ Real.exp (A*(‖z‖+1)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show graph (C a) = fun _ => a by funext z; simp [graph]]
    refine ⟨differentiable_const _, ‖a‖+1, by positivity, fun z => ?_⟩
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [norm_nonneg a, norm_nonneg z, mul_nonneg (norm_nonneg a) (norm_nonneg z)]
  | add P Q hp hq =>
    obtain ⟨hd,A,ha,hA⟩ := hp
    obtain ⟨he,D,hb,hD⟩ := hq
    have e : graph (P+Q) = fun z => graph P z + graph Q z := by ext; simp [graph]
    rw [e]
    refine ⟨hd.add he, A+D+1, by positivity, fun z => ?_⟩
    let r := ‖z‖+1
    have hr : 1 ≤ r := by simp [r]
    have h1 : ‖graph P z‖ ≤ Real.exp ((A+D)*r) :=
      (hA z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by linarith : A ≤ A+D) (by linarith : 0 ≤ r)))
    have h2 : ‖graph Q z‖ ≤ Real.exp ((A+D)*r) :=
      (hD z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by linarith : D ≤ A+D) (by linarith : 0 ≤ r)))
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← mul_two, add_mul (A+D) 1, one_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp r] : 2 ≤ Real.exp r)
      (Real.exp_pos _).le
  | mul_X P i hp =>
    obtain ⟨hd,A,ha,hA⟩ := hp
    have e : graph (P*X i) = fun z => graph P z * pt z (Complex.exp z) i := by
      funext z; simp [graph]
    rw [e]
    have hi : Differentiable ℂ (fun z => pt z (Complex.exp z) i) := by
      cases i with
      | inl => exact differentiable_id
      | inr => exact Complex.differentiable_exp
    refine ⟨hd.mul hi, A+1, by positivity, fun z => ?_⟩
    rw [norm_mul, add_mul, one_mul, Real.exp_add]
    apply mul_le_mul (hA z) _ (norm_nonneg _) (Real.exp_pos _).le
    cases i with
    | inl =>
      change ‖z‖ ≤ _
      linarith [Real.add_one_le_exp (‖z‖+1)]
    | inr =>
      change ‖Complex.exp z‖ ≤ _
      rw [Complex.norm_exp, Real.exp_le_exp]
      linarith [Complex.re_le_norm z]

lemma slice (P : B) (y : ℂ) :
    ∃ Q : Polynomial ℂ, ∀ x : ℂ, Q.eval x = eval (pt x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,fun x => by simp⟩
  | add P Q hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,fun x => by simp [hp,hq]⟩
  | mul_X P i hp =>
    obtain ⟨p,hp⟩ := hp
    cases i with
    | inl => exact ⟨p * Polynomial.X,fun x => by simp [hp,pt]⟩
    | inr => exact ⟨p * Polynomial.C y,fun x => by simp [hp,pt]⟩

lemma fiber (y : ℂ) (hy : y ≠ 0) : {z : ℂ | Complex.exp z = y}.Infinite := by
  let T := 2 * (Real.pi : ℂ) * Complex.I
  have ht : T ≠ 0 := by
    unfold T
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let f (n : ℤ) := Complex.log y + n * T
  have hinj : Function.Injective f := by
    intro m n e
    exact Int.cast_injective (mul_right_cancel₀ ht (add_left_cancel e))
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n,rfl⟩
  change Complex.exp (f n) = y
  exact (Complex.exp_eq_exp_iff_exists_int.mpr ⟨n,rfl⟩).trans (Complex.exp_log hy)

lemma intersection (P : B) (x y : ℂ) (hy : y ≠ 0) (h : eval (pt x y) P = 0) :
    ∃ z, graph P z = 0 := by
  by_contra! hn
  obtain ⟨hd,A,ha,hA⟩ := growth P
  obtain ⟨Q,hq⟩ := slice P y
  obtain ⟨R,hr⟩ := slice P y⁻¹
  let W := Q * R.comp (-Polynomial.X)
  have he (z : ℂ) : W.eval z = eval (pt z y) P * eval (pt (-z) y⁻¹) P := by
    simp [W, Polynomial.eval_comp,hq,hr]
  have hw : W = Polynomial.C (graph P 0 * graph P 0) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (fiber y hy).mono
    intro z hz
    change Complex.exp z = y at hz
    rw [Set.mem_ofPred, he, Polynomial.eval_C, ← symmetric hd hn ha hA z]
    simp only [graph,Complex.exp_neg,hz]
  have hx := he x
  rw [hw, Polynomial.eval_C, h, zero_mul] at hx
  exact mul_ne_zero (hn 0) (hn 0) hx
end ZilberOne

end


noncomputable section
namespace ExponentialCoupling
open MvPolynomial
abbrev Poly (ι : Type*) := MvPolynomial (ι ⊕ ι) ℂ
def onGraph {ι : Type*} (z : ι → ℂ) := Sum.elim z (fun i => Complex.exp (z i))
def uses {ι : Type*} (P : Poly ι) (i : ι) : Prop :=
  Sum.inl i ∈ P.vars ∨ Sum.inr i ∈ P.vars

variable {ι : Type*}

/-- Equation i can use its own pair and the pairs of its predecessors. -/
def Triangular (r : ι → ι → Prop) (P : ι → Poly ι) : Prop :=
  ∀ i j, uses (P i) j → j = i ∨ r j i

open scoped Classical in
/-- Freeze every pair other than i on the exponential graph. -/
def atPair (i : ι) (w : ι → ℂ) (a b : ℂ) : ι ⊕ ι → ℂ :=
  Sum.elim (fun j => if j = i then a else w j)
    (fun j => if j = i then b else Complex.exp (w j))

/-- The nonconstant slice can depend on the previously chosen coordinates. -/
def Varies (P : ι → Poly ι) : Prop :=
  ∀ i w, ∃ b : ℂ, b ≠ 0 ∧ ∃ a c : ℂ,
    eval (atPair i w a b) (P i) ≠ eval (atPair i w c b) (P i)

/-- Substitution in all but one coordinate gives a plane polynomial. -/
private lemma specialize (P : Poly ι) (i : ι) (w : ι → ℂ) :
    ∃ Q : ZilberOne.B, ∀ a b, eval (ZilberOne.pt a b) Q = eval (atPair i w a b) P := by
  classical
  let f : ι ⊕ ι → ZilberOne.B := Sum.elim
    (fun j => if j = i then X (Sum.inl 0) else C (w j))
    (fun j => if j = i then X (Sum.inr 0) else C (Complex.exp (w j)))
  refine ⟨bind₁ f P, ?_⟩
  intro a b
  have h := aeval_bind₁ (ZilberOne.pt a b) f P
  simp only [aeval_eq_eval] at h
  rw [h]
  suffices (fun j => eval (ZilberOne.pt a b) (f j)) = atPair i w a b by rw [this]
  funext j
  rcases j with j | j <;> by_cases he : j = i <;>
    simp [f, he, ZilberOne.pt, atPair]

/-- Every target value is reached if a single nonzero horizontal slice varies. -/
theorem plane_onto (Q : ZilberOne.B) (b : ℂ) (hb : b ≠ 0) (a c : ℂ)
    (h : eval (ZilberOne.pt a b) Q ≠ eval (ZilberOne.pt c b) Q) (t : ℂ) :
    ∃ z, ZilberOne.graph Q z = t := by
  obtain ⟨R,hr⟩ := ZilberOne.slice (Q - C t) b
  have hd : 0 < R.degree := by
    by_contra! hle
    have hc := Polynomial.eq_C_of_degree_le_zero hle
    have he : R.eval a = R.eval c := by rw [hc]; simp
    rw [hr,hr,map_sub,map_sub,eval_C,eval_C] at he
    exact h (sub_left_inj.mp he)
  obtain ⟨x,hx⟩ := Complex.exists_root hd
  obtain ⟨z,hz⟩ := ZilberOne.intersection (Q-C t) x b hb ((hr x).symm.trans hx)
  unfold ZilberOne.graph at hz
  rw [map_sub,eval_C,sub_eq_zero] at hz
  exact ⟨z,hz⟩

private lemma depends (P : Poly ι) (u v : ι ⊕ ι → ℂ)
    (h : ∀ j ∈ P.vars, u j = v j) : eval u P = eval v P := by
  apply hom_congr_vars _ _ rfl
  · ext a; simp
  · intro j hj _
    simpa using h j hj

/-- The local assumption asks only for ordinary polynomial points, with the
new additive and multiplicative variables still independent. -/
theorem solve {r : ι → ι → Prop} (hw : WellFounded r) (P : ι → Poly ι)
    (ht : Triangular r P) (t : ι → ℂ)
    (hf : ∀ i w, ∃ a b : ℂ, b ≠ 0 ∧ eval (atPair i w a b) (P i) = t i) :
    ∃ z : ι → ℂ, ∀ i, eval (onGraph z) (P i) = t i := by
  classical
  have step (i : ι) (w : ι → ℂ) :
      ∃ z, eval (atPair i w z (Complex.exp z)) (P i) = t i := by
    obtain ⟨a,b,hb,he⟩ := hf i w
    obtain ⟨Q,hq⟩ := specialize (P i) i w
    have h0 : eval (ZilberOne.pt a b) (Q - C (t i)) = 0 := by
      rw [map_sub,eval_C,hq,he,sub_self]
    obtain ⟨z,hz⟩ := ZilberOne.intersection _ _ _ hb h0
    unfold ZilberOne.graph at hz
    rw [map_sub,eval_C,hq,sub_eq_zero] at hz
    exact ⟨z,hz⟩
  choose pick hpick using step
  let fill (i : ι) (prev : ∀ j, r j i → ℂ) (j : ι) :=
    if e : r j i then prev j e else 0
  let nextVal (i : ι) (prev : ∀ j, r j i → ℂ) := pick i (fill i prev)
  let z := hw.fix (C := fun _ => ℂ) nextVal
  refine ⟨z, fun i => ?_⟩
  let w := fill i (fun j _ => z j)
  have he : z i = pick i w := hw.fix_eq nextVal i
  have hc := hpick i w
  rw [← he] at hc
  refine (depends (P i) _ _ ?_).trans hc
  rintro (j|j) hj
  · rcases ht i j (Or.inl hj) with e|e
    · simp [e,onGraph,atPair]
    · simp [onGraph,atPair,w,fill,e]; grind
  · rcases ht i j (Or.inr hj) with e|e
    · simp [e,onGraph,atPair]
    · simp [onGraph,atPair,w,fill,e]; grind

/-- Simultaneous surjectivity, including infinite well-founded systems. -/
theorem onto {r : ι → ι → Prop} (hw : WellFounded r) (P : ι → Poly ι)
    (ht : Triangular r P) (hv : Varies P) :
    Function.Surjective (fun z : ι → ℂ => fun i => eval (onGraph z) (P i)) := by
  intro t
  suffices h : ∀ i w, ∃ a b : ℂ, b ≠ 0 ∧ eval (atPair i w a b) (P i) = t i by
    obtain ⟨z,hz⟩ := solve hw P ht t h
    exact ⟨z,funext hz⟩
  intro i w
  obtain ⟨Q,hq⟩ := specialize (P i) i w
  obtain ⟨b,hb,a,c,he⟩ := hv i w
  obtain ⟨z,hz⟩ := plane_onto Q b hb a c (by rw [hq,hq]; exact he) (t i)
  exact ⟨z,Complex.exp z,Complex.exp_ne_zero z,(hq _ _).symm.trans hz⟩

end ExponentialCoupling
end

open scoped Classical
theorem solution {ι : Type*} {r : ι → ι → Prop} (hw : WellFounded r)
    (P : ι → MvPolynomial (ι ⊕ ι) ℂ)
    (ht : ∀ i j, (Sum.inl j ∈ (P i).vars ∨ Sum.inr j ∈ (P i).vars) → j = i ∨ r j i)
    (hv : ∀ (i : ι) (w : ι → ℂ), ∃ b : ℂ, b ≠ 0 ∧ ∃ a c : ℂ,
      MvPolynomial.eval (Sum.elim (fun j => if j = i then a else w j)
        (fun j => if j = i then b else Complex.exp (w j))) (P i) ≠
      MvPolynomial.eval (Sum.elim (fun j => if j = i then c else w j)
        (fun j => if j = i then b else Complex.exp (w j))) (P i)) :
    Function.Surjective (fun z : ι → ℂ => fun i =>
      MvPolynomial.eval (Sum.elim z (fun j => Complex.exp (z j))) (P i)) := by
  exact ExponentialCoupling.onto hw P ht hv
