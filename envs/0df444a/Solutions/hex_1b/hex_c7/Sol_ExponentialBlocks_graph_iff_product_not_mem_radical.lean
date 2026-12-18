-- Prove2me | solution 1 for ExponentialBlocks.graph_iff_product_not_mem_radical
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T09:09:04.854708+00:00
-- url     : https://prove2.me/submissions/7d0405c2-2d72-42ef-888c-ee3d49146f44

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
namespace ExponentialBlocks
open MvPolynomial
variable {ι J : Type*}

abbrev Poly (ι : Type*) := MvPolynomial (ι ⊕ ι) ℂ

/-- Left variables are additive coordinates, right variables are multiplicative. -/
def onGraph (z : ι → ℂ) := Sum.elim z (fun i => Complex.exp (z i))

/-- An ordinary zero in the product of affine space and the torus. -/
def HasPoint (P : Poly ι) : Prop :=
  ∃ x y : ι → ℂ, (∀ i, y i ≠ 0) ∧ eval (Sum.elim x y) P = 0

/-- Freeze every pair except the one at i. -/
private lemma move (P : Poly ι) (x y : ι → ℂ) (i : ι) (hy : y i ≠ 0)
    (hp : eval (Sum.elim x y) P = 0) [DecidableEq ι] :
    ∃ z : ℂ, eval (Sum.elim (Function.update x i z)
      (Function.update y i (Complex.exp z))) P = 0 := by
  let f : ι ⊕ ι → ZilberOne.B := Sum.elim
    (fun j => if j = i then X (Sum.inl 0) else C (x j))
    (fun j => if j = i then X (Sum.inr 0) else C (y j))
  have hs (a b : ℂ) :
      eval (ZilberOne.pt a b) (bind₁ f P) =
        eval (Sum.elim (Function.update x i a) (Function.update y i b)) P := by
    have h := aeval_bind₁ (ZilberOne.pt a b) f P
    simp only [aeval_eq_eval] at h
    rw [h]
    suffices (fun j => eval (ZilberOne.pt a b) (f j)) =
        Sum.elim (Function.update x i a) (Function.update y i b) by rw [this]
    funext j
    rcases j with j | j <;> by_cases he : j = i <;>
      simp [f, he, ZilberOne.pt, Function.update]
  have h0 := hs (x i) (y i)
  rw [Function.update_eq_self, Function.update_eq_self, hp] at h0
  obtain ⟨z,hz⟩ := ZilberOne.intersection _ _ _ hy h0
  exact ⟨z,(hs z (Complex.exp z)).symm.trans hz⟩

/-- Impose any finite set of exponential relations while keeping P zero. -/
theorem impose (P : Poly ι) (h : HasPoint P) (s : Finset ι) :
    ∃ x y : ι → ℂ, (∀ i, y i ≠ 0) ∧ eval (Sum.elim x y) P = 0 ∧
      ∀ i ∈ s, y i = Complex.exp (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,y,hy,hp⟩ := h
    exact ⟨x,y,hy,hp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,y,hy,hp,hs⟩ := ih
    obtain ⟨z,hz⟩ := move P x y i (hy i) hp
    refine ⟨Function.update x i z, Function.update y i (Complex.exp z), ?_, hz, ?_⟩
    · intro j
      by_cases he : j = i
      · subst j; simp
      · simpa [he] using hy j
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp
      · have he : j ≠ i := fun e => hi (e ▸ hj)
        simpa [he] using hs j hj

private lemma agree (P : Poly ι) (u v : ι ⊕ ι → ℂ) (h : ∀ j ∈ P.vars, u j = v j) :
    eval u P = eval v P := by
  apply hom_congr_vars _ _ rfl
  · ext a; simp
  · intro j hj _
    simpa using h j hj

/-- An exponential zero exists exactly when an ordinary torus point exists.
Only the finitely many right variables appearing in P must be processed. -/
theorem single (P : Poly ι) :
    (∃ z : ι → ℂ, eval (onGraph z) P = 0) ↔ HasPoint P := by
  classical
  refine ⟨fun ⟨z,hz⟩ => ⟨z,_,fun i => Complex.exp_ne_zero (z i),hz⟩,fun h => ?_⟩
  obtain ⟨x,y,_,hp,hs⟩ := impose P h (P.vars.image (Sum.elim id id))
  refine ⟨x, (agree P _ _ ?_).trans hp⟩
  rintro (i|i) hi
  · rfl
  · exact (hs i (Finset.mem_image.mpr ⟨Sum.inr i, hi, rfl⟩)).symm

/-- Both xᵢ and yᵢ count as the same coordinate, even across equations. -/
def uses (P : Poly ι) (i : ι) : Prop :=
  Sum.inl i ∈ P.vars ∨ Sum.inr i ∈ P.vars

def Independent (P : J → Poly ι) : Prop :=
  ∀ i a b, uses (P a) i → uses (P b) i → a = b

/-- Even an infinite independent family can be solved from individual witnesses. -/
theorem independent (P : J → Poly ι) (hd : Independent P) :
    (∃ z : ι → ℂ, ∀ j, eval (onGraph z) (P j) = 0) ↔ ∀ j, HasPoint (P j) := by
  classical
  refine ⟨fun ⟨z,hz⟩ j => (single _).mp ⟨z,hz j⟩,fun h => ?_⟩
  choose w hw using fun j => (single (P j)).mpr (h j)
  let z (i : ι) := if e : ∃ j, uses (P j) i then w e.choose i else 0
  have he (j : J) (i : ι) (hij : uses (P j) i) : z i = w j i := by
    have e : ∃ b, uses (P b) i := ⟨j,hij⟩
    unfold z
    rw [dif_pos e, hd i e.choose j e.choose_spec hij]
  refine ⟨z,fun j => (agree (P j) _ _ ?_).trans (hw j)⟩
  rintro (i|i) hi
  · exact he j i (Or.inl hi)
  · exact congrArg Complex.exp (he j i (Or.inr hi))

section Ideals
variable [Fintype ι]

/-- An ideal with independent generators meets the exponential graph iff
its variety meets the torus. No primality or dimension assumption is needed. -/
theorem ideal_iff (I : Ideal (Poly ι)) (P : J → Poly ι)
    (hgen : I = Ideal.span (Set.range P)) (hd : Independent P) :
    (∃ z : ι → ℂ, ∀ Q ∈ I, eval (onGraph z) Q = 0) ↔
      (∏ i : ι, (X (Sum.inr i) : Poly ι)) ∉ I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, mem_vanishingIdeal_iff]
  constructor
  · rintro ⟨z,hz⟩ h
    have hz' : onGraph z ∈ zeroLocus ℂ I := by
      rw [mem_zeroLocus_iff, aeval_eq_eval]
      exact hz
    have he := h _ hz'
    rw [aeval_eq_eval, map_prod] at he
    apply (Finset.prod_ne_zero_iff.mpr ?_) he
    intro i _
    rw [eval_X]
    exact Complex.exp_ne_zero _
  · intro h
    push Not at h
    obtain ⟨v,hv,hy⟩ := h
    rw [aeval_eq_eval, map_prod, Finset.prod_ne_zero_iff] at hy
    have he : Sum.elim (fun i => v (Sum.inl i)) (fun i => v (Sum.inr i)) = v := by
      funext i; cases i <;> rfl
    have ht (j : J) : HasPoint (P j) := by
      refine ⟨fun i => v (Sum.inl i), fun i => v (Sum.inr i), ?_, ?_⟩
      · intro i
        simpa using hy i (Finset.mem_univ _)
      · have hj : P j ∈ I := by
          rw [hgen]
          exact Ideal.subset_span (Set.mem_range_self _)
        rw [he, ← aeval_eq_eval]
        exact mem_zeroLocus_iff.mp hv _ hj
    obtain ⟨z,hz⟩ := (independent P hd).mpr ht
    have hle : I ≤ RingHom.ker (eval (onGraph z)) := by
      rw [hgen, Ideal.span_le]
      rintro _ ⟨j,rfl⟩
      exact RingHom.mem_ker.mpr (hz j)
    exact ⟨z,fun _ hQ => RingHom.mem_ker.mp (hle hQ)⟩

end Ideals
end ExponentialBlocks
end

theorem solution {ι J : Type*} [Fintype ι] (P : J → MvPolynomial (ι ⊕ ι) ℂ)
    (hd : ∀ (i : ι) (a b : J),
      (Sum.inl i ∈ (P a).vars ∨ Sum.inr i ∈ (P a).vars) →
      (Sum.inl i ∈ (P b).vars ∨ Sum.inr i ∈ (P b).vars) → a = b)
    (I : Ideal (MvPolynomial (ι ⊕ ι) ℂ)) (hgen : I = Ideal.span (Set.range P)) :
    (∃ z : ι → ℂ, ∀ Q ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) Q = 0) ↔
    (∏ i : ι, (MvPolynomial.X (Sum.inr i) : MvPolynomial (ι ⊕ ι) ℂ)) ∉ I.radical := by
  exact ExponentialBlocks.ideal_iff I P hgen hd
