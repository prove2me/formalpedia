-- Prove2me | solution 1 for OAI.VelocityDetection.main_result
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T09:45:54.03198+00:00
-- url     : https://prove2.me/submissions/c4915e53-7494-41aa-b385-0c5905ba64fb

import Mathlib
import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Definitions.hex_a6.hex_bc.Def_VelocityDetectionPrograms
import Definitions.hex_c7.hex_42.Def_OAIQ539Nsv002
import Theorems.hex_c5.hex_9f.Thm_OAI_VelocityDetection_MachineCylinder_analytic_result
import Theorems.hex_34.hex_bf.Thm_OAI_VelocityDetection_MachineTorus_analytic_result

section
-- module Solutions.OAIQ539NSV.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothExpressions
attribute [-instance] _root_.OAI.VelocityDetection.Effective.Expr.instAdd _root_.OAI.VelocityDetection.Effective.Expr.instDiv _root_.OAI.VelocityDetection.Effective.Expr.instInv _root_.OAI.VelocityDetection.Effective.Expr.instMul _root_.OAI.VelocityDetection.Effective.Expr.instNeg _root_.OAI.VelocityDetection.Effective.Expr.instOfNat _root_.OAI.VelocityDetection.Effective.Expr.instSub
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_initialCode _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_radius _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_spacing _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_start _root_.OAI.VelocityDetection.Effective.ArrayRecipe.valid_duration _root_.OAI.VelocityDetection.Effective.ArrayRecipe.valid_radius _root_.OAI.VelocityDetection.Effective.ArrayRecipe.valid_spacing _root_.OAI.VelocityDetection.Effective.ArrayRecipe.valid_start _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.Effective.Expr.eval_add _root_.OAI.VelocityDetection.Effective.Expr.eval_div _root_.OAI.VelocityDetection.Effective.Expr.eval_inv _root_.OAI.VelocityDetection.Effective.Expr.eval_lit0 _root_.OAI.VelocityDetection.Effective.Expr.eval_lit1 _root_.OAI.VelocityDetection.Effective.Expr.eval_lit1024 _root_.OAI.VelocityDetection.Effective.Expr.eval_lit16 _root_.OAI.VelocityDetection.Effective.Expr.eval_lit2 _root_.OAI.VelocityDetection.Effective.Expr.eval_lit3 _root_.OAI.VelocityDetection.Effective.Expr.eval_lit3000 _root_.OAI.VelocityDetection.Effective.Expr.eval_lit8 _root_.OAI.VelocityDetection.Effective.Expr.eval_mul _root_.OAI.VelocityDetection.Effective.Expr.eval_nat _root_.OAI.VelocityDetection.Effective.Expr.eval_neg _root_.OAI.VelocityDetection.Effective.Expr.eval_rat _root_.OAI.VelocityDetection.Effective.Expr.eval_sub _root_.OAI.VelocityDetection.Effective.Expr.eval_subst _root_.OAI.VelocityDetection.Effective.Expr.eval_sumFin _root_.OAI.VelocityDetection.Effective.Expr.eval_sumList _root_.OAI.VelocityDetection.Effective.Expr.eval_var _root_.OAI.VelocityDetection.Effective.Expr.valid_add _root_.OAI.VelocityDetection.Effective.Expr.valid_div _root_.OAI.VelocityDetection.Effective.Expr.valid_inv _root_.OAI.VelocityDetection.Effective.Expr.valid_lit0 _root_.OAI.VelocityDetection.Effective.Expr.valid_lit1 _root_.OAI.VelocityDetection.Effective.Expr.valid_lit1024 _root_.OAI.VelocityDetection.Effective.Expr.valid_lit16 _root_.OAI.VelocityDetection.Effective.Expr.valid_lit2 _root_.OAI.VelocityDetection.Effective.Expr.valid_lit3 _root_.OAI.VelocityDetection.Effective.Expr.valid_lit3000 _root_.OAI.VelocityDetection.Effective.Expr.valid_lit8 _root_.OAI.VelocityDetection.Effective.Expr.valid_mul _root_.OAI.VelocityDetection.Effective.Expr.valid_nat _root_.OAI.VelocityDetection.Effective.Expr.valid_neg _root_.OAI.VelocityDetection.Effective.Expr.valid_rat _root_.OAI.VelocityDetection.Effective.Expr.valid_sub _root_.OAI.VelocityDetection.Effective.Expr.valid_var _root_.OAI.VelocityDetection.Effective.Recipe.eval_center _root_.OAI.VelocityDetection.Effective.Recipe.eval_glue _root_.OAI.VelocityDetection.Effective.Recipe.eval_packet _root_.OAI.VelocityDetection.Effective.Recipe.eval_step _root_.OAI.VelocityDetection.Effective.Recipe.eval_theta _root_.OAI.VelocityDetection.Effective.Recipe.eval_window _root_.OAI.VelocityDetection.Effective.Recipe.valid_glue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective
open Polynomial Set Function Filter
open scoped BigOperators Topology ContDiff

theorem poly_next (p : Poly) : poly (nextPoly p) = X^2*(poly p-(poly p).derivative) := by
  induction p with
  | nil => simp [poly,nextPoly]
  | cons kq ps ih =>
    rcases kq with ⟨k,q⟩
    simp only [poly,nextPoly,ih,Polynomial.derivative_add,Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow,Rat.cast_mul,Rat.cast_neg,Rat.cast_natCast]
    cases k with
    | zero => simp <;> ring
    | succ k => simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,pow_succ,map_mul,map_add,map_neg,map_one] <;> ring

theorem hasDerivAt_flat (p : Poly) (x : ℝ) :
    HasDerivAt (flat p) (flat (nextPoly p) x) x := by
  change HasDerivAt (fun y => (poly p).eval y⁻¹ * expNegInvGlue y)
    ((poly (nextPoly p)).eval x⁻¹ * expNegInvGlue x) x
  rw [poly_next]
  exact expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (poly p) x

theorem polyBound_nonneg (p : Poly) : 0 ≤ polyBound p := by
  induction p with
  | nil => rfl
  | cons kq ps ih =>
    rcases kq with ⟨k,q⟩
    exact add_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) ih

theorem monomial_exp_bound (y : ℝ) (hy : 0 ≤ y) (k : ℕ) :
    y^k * Real.exp (-y) ≤ k.factorial := by
  have h := Real.pow_div_factorial_le_exp y hy k
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have he : 0 < Real.exp y := Real.exp_pos _
  rw [div_le_iff₀ hf] at h
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ he]
  nlinarith

theorem flat_bound (p : Poly) (x : ℝ) : |flat p x| ≤ (polyBound p:ℝ) := by
  by_cases hx : x ≤ 0
  · simp only [flat,expNegInvGlue.zero_of_nonpos hx,mul_zero,abs_zero]
    exact_mod_cast polyBound_nonneg p
  have hx' : 0 < x := lt_of_not_ge hx
  induction p with
  | nil => simp [flat,poly,polyBound]
  | cons kq ps ih =>
    rcases kq with ⟨k,q⟩
    have he : flat ((k,q)::ps) x = (q:ℝ)*x⁻¹^k*Real.exp (-x⁻¹)+flat ps x := by
      simp [flat,poly,expNegInvGlue,ite_eq_right hx,add_mul]
    rw [he]
    calc
      |(q:ℝ)*x⁻¹^k*Real.exp (-x⁻¹)+flat ps x| ≤
          |(q:ℝ)*x⁻¹^k*Real.exp (-x⁻¹)|+|flat ps x| := abs_add_le _ _
      _ ≤ |(q:ℝ)| *(k.factorial:ℝ)+(polyBound ps:ℝ) := by
        apply add_le_add _ ih
        rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hx'.le) _),
          abs_of_pos (Real.exp_pos _),mul_assoc]
        exact mul_le_mul_of_nonneg_left (monomial_exp_bound x⁻¹ (inv_nonneg.mpr hx'.le) k)
          (abs_nonneg (q:ℝ))
      _ = (polyBound ((k,q)::ps):ℝ) := by simp [polyBound]

theorem flat_lipschitz (p : Poly) (x y : ℝ) :
    |flat p x-flat p y| ≤ (polyBound (nextPoly p):ℝ)*|x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := flat p) (f' := flat (nextPoly p)) (s := (Set.univ : Set ℝ))
    (fun z _ => (hasDerivAt_flat p z).hasDerivWithinAt)
    (fun z _ => by simpa only [Real.norm_eq_abs] using flat_bound (nextPoly p) z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Polynomial Set Function Filter
open scoped BigOperators Topology ContDiff
variable {n : ℕ}

theorem valid_diff {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) (i : Fin n) :
    (e.diff i).Valid x := by
  induction e with
  | rat | var => trivial
  | add a b ha hb => exact ⟨ha h.1,hb h.2⟩
  | neg a ha => exact ha h
  | mul a b ha hb => exact ⟨⟨ha h.1,h.2⟩,⟨h.1,hb h.2⟩⟩
  | inv a ha => exact ⟨ha h.1,⟨h,h⟩⟩
  | flat p a ha => exact ⟨h,ha h⟩

theorem continuousAt_eval {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) :
    ContinuousAt (fun y => e.eval y) x := by
  induction e with
  | rat => exact continuousAt_const
  | var i => exact (continuous_apply i).continuousAt
  | add a b ha hb => exact (ha h.1).add (hb h.2)
  | neg a ha => exact (ha h).neg
  | mul a b ha hb => exact (ha h.1).mul (hb h.2)
  | inv a ha => exact (ha h.1).inv₀ h.2
  | flat p a ha => exact (contDiff_flat p).continuous.continuousAt.comp (ha h)

theorem valid_eventually {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) :
    ∀ᶠ y in 𝓝 x, e.Valid y := by
  induction e with
  | rat | var => exact Filter.Eventually.of_forall (fun _ => trivial)
  | add a b ha hb | mul a b ha hb => exact (ha h.1).and (hb h.2)
  | neg a ha | flat _ a ha => exact ha h
  | inv a ha => exact (ha h.1).and ((a.continuousAt_eval h.1).eventually_ne h.2)

theorem hasDerivAt_eval {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) (i : Fin n) :
    HasDerivAt (fun s => e.eval (Function.update x i s)) ((e.diff i).eval x) (x i) := by
  induction e with
  | rat q => simpa only [diff,eval,Rat.cast_zero] using hasDerivAt_const (x i) (q:ℝ)
  | var j =>
    by_cases hij : i=j
    · subst j
      convert! hasDerivAt_id (x i) using 1 <;> simp [eval,diff]
      rfl
    · simpa [eval,diff,hij,Ne.symm hij] using hasDerivAt_const (x i) (x j)
  | add a b ha hb => exact (ha h.1).add (hb h.2)
  | neg a ha => exact (ha h).neg
  | mul a b ha hb =>
    convert! (ha h.1).mul (hb h.2) using 1
    all_goals try with_reducible_and_instances rfl
    first | rfl | simp only [Function.update_eq_self,diff,eval]
  | inv a ha =>
    convert! (ha h.1).inv (by simpa only [Function.update_eq_self] using h.2) using 1
    all_goals try with_reducible_and_instances rfl
    try rfl
    simp only [diff,eval,Function.update_eq_self]
    ring
  | flat p a ha =>
    have hh := ha h
    have he : Function.update x i (x i) = x := Function.update_eq_self _ _
    have hf := hasDerivAt_flat p (a.eval (Function.update x i (x i)))
    convert! hf.comp (x i) hh using 1
    all_goals try with_reducible_and_instances rfl
    first | rfl | simp only [he,diff,eval]

theorem valid_jet {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) (is : List (Fin n)) :
    (e.jet is).Valid x := by
  induction is generalizing e with
  | nil => exact h
  | cons i is ih => exact ih _ (e.valid_diff h i)

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped BigOperators Topology

theorem cast_polyEval (p : Poly) (q : ℚ) :
    (polyEval p q:ℝ) = (poly p).eval (q:ℝ) := by
  induction p with
  | nil => simp [polyEval,poly]
  | cons kq ps ih =>
    rcases kq with ⟨k,c⟩
    simp [polyEval,poly,ih]

theorem expError_nonneg (q : ℚ) (n : ℕ) : 0 ≤ expError q n := by unfold expError; positivity

theorem exp_error {q : ℚ} {n : ℕ} (h : |q|/(n+1) ≤ (1/2:ℚ)) :
    |Real.exp (q:ℝ)-(expSum q n:ℝ)| ≤ (expError q n:ℝ) := by
  have hh : ‖(q:ℂ)‖/(n+1:ℝ) ≤ 1/2 := by
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
    have hh : ((|q|/(n+1):ℚ):ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr h
    simpa only [Rat.cast_div,Rat.cast_abs,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,
      Rat.cast_ofNat] using hh
  have hc := Complex.exp_bound' (x := (q:ℂ)) (n := n) (by simpa using hh)
  have he : Complex.exp (q:ℂ)-(∑ k ∈ Finset.range n, (q:ℂ)^k/k.factorial) =
      Complex.ofReal (Real.exp (q:ℝ)-(expSum q n:ℝ)) := by
    simp [expSum,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_exp]
  rw [he,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_ratCast,Complex.norm_real,
    Real.norm_eq_abs] at hc
  simpa only [expError,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_abs,Rat.cast_natCast,
    Rat.cast_ofNat] using hc

theorem flatRound_certifies (p : Poly) (q : ℚ) (n : ℕ) :
    (flatRound p q n).Certifies (flat p (q:ℝ)) := by
  unfold flatRound
  split_ifs with hq he
  · refine ⟨le_rfl,?_⟩
    have hh : (q:ℝ) ≤ 0 := by exact_mod_cast hq
    simp [flat,expNegInvGlue.zero_of_nonpos hh]
  · refine ⟨mul_nonneg (abs_nonneg _) (expError_nonneg _ _),?_⟩
    have hp : (0:ℝ) < q := by exact_mod_cast lt_of_not_ge hq
    have hh := exp_error (q := -q⁻¹) (n := n) (by simpa only [abs_neg] using he.1)
    simp only [flat,expNegInvGlue,ite_eq_right (not_le_of_gt hp),
      Rat.cast_mul,cast_polyEval,Rat.cast_inv]
    rw [← mul_sub,abs_mul]
    convert mul_le_mul_of_nonneg_left hh (abs_nonneg ((poly p).eval (q:ℝ)⁻¹)) using 1 <;>
      first | rfl | simp only [Rat.cast_neg,Rat.cast_inv,Rat.cast_abs,cast_polyEval]
  · refine ⟨mul_nonneg (polyBound_nonneg _) (abs_nonneg _),?_⟩
    simpa only [Ball.center,Ball.radius,Rat.cast_zero,sub_zero,flat_zero,Rat.cast_mul,Rat.cast_abs]
      using flat_lipschitz p (q:ℝ) 0

theorem flatRound_radius_nonneg (p : Poly) (q : ℚ) (n : ℕ) :
    0 ≤ (flatRound p q n).radius := (flatRound_certifies p q n).1

theorem flatRound_small_bound (p : Poly) (q : ℚ) (n : ℕ) :
    (flatRound p q n).radius ≤ polyBound (nextPoly p)*|q| := by
  unfold flatRound
  split_ifs with hq he
  · exact mul_nonneg (polyBound_nonneg _) (abs_nonneg _)
  · exact he.2
  · exact le_rfl

theorem flatRound_exp_bound (p : Poly) {q : ℚ} (hq : 0 < q) (n : ℕ)
    (he : |q⁻¹|/(n+1) ≤ (1/2:ℚ)) :
    (flatRound p q n).radius ≤ |polyEval p q⁻¹| *expError (-q⁻¹) n := by
  unfold flatRound
  rw [ite_eq_right (not_le_of_gt hq)]
  split_ifs with h
  · exact le_rfl
  · exact le_of_lt (lt_of_not_ge (fun hh => h ⟨he,hh⟩))

theorem flatRound_nonpos (p : Poly) {q : ℚ} (hq : q ≤ 0) (n : ℕ) :
    flatRound p q n = ⟨0,0⟩ := by simp only [flatRound,ite_eq_left hq]

theorem flatRound_radius_tendsto (p : Poly) {q : ℕ → ℚ} {x : ℝ}
    (hq : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => ((flatRound p (q n) n).radius:ℝ)) atTop (𝓝 0) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have he := hq.eventually_lt_const hx
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    rw [flatRound_nonpos p (by exact_mod_cast hn.le)]
    norm_num
  · apply squeeze_zero (fun n => by exact_mod_cast flatRound_radius_nonneg p (q n) n)
      (g := fun n => (polyBound (nextPoly p):ℝ)*|(q n:ℝ)|)
      (fun n => by exact_mod_cast flatRound_small_bound p (q n) n)
    simpa using hq.abs.const_mul (polyBound (nextPoly p):ℝ)
  · have hi := hq.inv₀ (ne_of_gt hx)
    have hi_abs : Tendsto (fun n => |((q n)⁻¹:ℚ)|.cast) atTop (𝓝 |x⁻¹|) := by
      simpa only [Rat.cast_inv,Rat.cast_abs] using hi.abs
    have hb := hi_abs.eventually_lt_const (show |x⁻¹| < |x⁻¹|+1 by linarith)
    have hp := hq.eventually_const_lt hx
    let C : ℝ := |x⁻¹|+1
    have hC : 0 ≤ C := by dsimp [C] <;> positivity
    have hf : Tendsto (fun n : ℕ => C^n/(n.factorial:ℝ)) atTop (𝓝 0) :=
      FloorSemiring.tendsto_pow_div_factorial_atTop C
    have he : Tendsto (fun n => (expError (-(q n)⁻¹) n:ℝ)) atTop (𝓝 0) := by
      apply squeeze_zero' (g := fun n : ℕ => C^n/(n.factorial:ℝ)*2)
        (Filter.Eventually.of_forall (fun n => by exact_mod_cast expError_nonneg (-(q n)⁻¹) n))
        (by
          filter_upwards [hb] with n hn
          simp only [expError,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_abs,
            Rat.cast_inv,Rat.cast_natCast,Rat.cast_ofNat,abs_neg]
          gcongr
          simpa only [Rat.cast_abs,Rat.cast_inv] using hn.le)
        (by simpa using hf.mul_const 2)
    have hv : Tendsto (fun n => (polyEval p (q n)⁻¹:ℝ)) atTop (𝓝 ((poly p).eval x⁻¹)) := by
      simpa only [cast_polyEval,Rat.cast_inv,Function.comp_def] using ((poly p).continuous.tendsto x⁻¹).comp hi
    have he' : Tendsto (fun n => (|polyEval p (q n)⁻¹| *expError (-(q n)⁻¹) n:ℝ)) atTop (𝓝 0) := by
      simpa only [Rat.cast_mul,Rat.cast_abs,mul_zero] using hv.abs.mul he
    have hden : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hr : Tendsto (fun n : ℕ => C/(n+1:ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hden).const_mul C
    have hs := hr.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
    apply squeeze_zero' (g := fun n => (|polyEval p (q n)⁻¹| *expError (-(q n)⁻¹) n:ℝ))
      (Filter.Eventually.of_forall (fun n => by exact_mod_cast flatRound_radius_nonneg p (q n) n))
      (by
        filter_upwards [hp,hb,hs] with n hpn hbn hsn
        have hrn : |(q n)⁻¹|/(n+1) ≤ (1/2:ℚ) := by
          have hd : (0:ℝ) < (n:ℝ)+1 := by positivity
          have hh : ((|(q n)⁻¹|/(n+1):ℚ):ℝ) < ((1/2:ℚ):ℝ) := by
            simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat]
              using (div_le_div_of_nonneg_right hbn.le hd.le).trans_lt hsn
          exact Rat.cast_le.mp hh.le
        exact_mod_cast flatRound_exp_bound p (by exact_mod_cast hpn) n hrn)
      he'

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.Ball
open Set Filter Function
open scoped Topology

theorem certifies_atom (q : ℚ) : (atom q).Certifies (q:ℝ) := by
  simp [atom,Certifies]

theorem certifies_add {a b : Ball} {x y : ℝ} (ha : a.Certifies x) (hb : b.Certifies y) :
    (a.add b).Certifies (x+y) := by
  refine ⟨add_nonneg ha.1 hb.1,?_⟩
  change |x+y-((a.center+b.center:ℚ):ℝ)| ≤ ((a.radius+b.radius:ℚ):ℝ)
  rw [Rat.cast_add,Rat.cast_add,show x+y-((a.center:ℝ)+(b.center:ℝ)) =
    (x-(a.center:ℝ))+(y-(b.center:ℝ)) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha.2 hb.2)

theorem certifies_neg {a : Ball} {x : ℝ} (ha : a.Certifies x) :
    a.neg.Certifies (-x) := by
  refine ⟨ha.1,?_⟩
  simpa only [neg,Rat.cast_neg,neg_sub_neg,abs_sub_comm] using ha.2

theorem certifies_mul {a b : Ball} {x y : ℝ} (ha : a.Certifies x) (hb : b.Certifies y) :
    (a.mul b).Certifies (x*y) := by
  refine ⟨add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hb.1)
    (mul_nonneg (abs_nonneg _) ha.1)) (mul_nonneg ha.1 hb.1),?_⟩
  simp only [mul,Rat.cast_mul,Rat.cast_add,Rat.cast_abs]
  have he : x*y-(a.center:ℝ)*(b.center:ℝ) =
      (a.center:ℝ)*(y-(b.center:ℝ))+(b.center:ℝ)*(x-(a.center:ℝ))+
        (x-(a.center:ℝ))*(y-(b.center:ℝ)) := by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ha.2 (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul ha.2 hb.2 (abs_nonneg _) (by exact_mod_cast ha.1)

theorem certifies_inv {a : Ball} {x : ℝ} (ha : a.Certifies x) (hs : a.invSafe = true) :
    a.inv.Certifies x⁻¹ := by
  have hs' : a.radius < |a.center| := of_decide_eq_true hs
  have hc : (0:ℝ) < |(a.center:ℝ)| := by exact_mod_cast lt_of_le_of_lt ha.1 hs'
  have hr : (a.radius:ℝ) < |(a.center:ℝ)| := by exact_mod_cast hs'
  have hx : |(a.center:ℝ)|-(a.radius:ℝ) ≤ |x| := by
    have hh := abs_sub_abs_le_abs_sub (a.center:ℝ) x
    rw [abs_sub_comm] at hh
    linarith [ha.2]
  have hxpos : 0 < |x| := lt_of_lt_of_le (sub_pos.mpr hr) hx
  refine ⟨div_nonneg ha.1 (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hs'.le)),?_⟩
  simp only [inv,Rat.cast_inv,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_abs]
  rw [inv_sub_inv (abs_pos.mp hxpos) (abs_pos.mp hc),abs_div,abs_mul,abs_sub_comm]
  apply (div_le_div₀ (by exact_mod_cast ha.1) ha.2 (mul_pos hc (sub_pos.mpr hr)) ?_)
  nlinarith [mul_le_mul_of_nonneg_right hx hc.le]

theorem certifies_flat (p : Poly) {a : Ball} {x : ℝ} (ha : a.Certifies x) (k : ℕ) :
    (a.flat p k).Certifies (Effective.flat p x) := by
  have hb := flatRound_certifies p a.center k
  refine ⟨add_nonneg hb.1 (mul_nonneg (polyBound_nonneg _) ha.1),?_⟩
  simp only [flat,Rat.cast_add,Rat.cast_mul]
  have hh := abs_sub_le (Effective.flat p x) (Effective.flat p (a.center:ℝ))
    ((flatRound p a.center k).center:ℝ)
  have hB : (0:ℝ) ≤ (polyBound (nextPoly p):ℝ) := by exact_mod_cast polyBound_nonneg _
  have hL := (flat_lipschitz p x (a.center:ℝ)).trans (mul_le_mul_of_nonneg_left ha.2 hB)
  linarith [hb.2]

theorem converges_atom (q : ℚ) : Converges (fun _ => atom q) (q:ℝ) :=
  ⟨tendsto_const_nhds,by simp [atom]⟩

end VelocityDetection.Effective.Ball
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ChartRouting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.ChartRouting
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open Expanding CenterPaths SpatialCalculus
variable (A : RoutingData)

theorem path_source (N n : ℕ) (c : A.Instruction n) {s : ℝ} (hs : s ≤ n) :
    path A N n c s = origin + ![scale A N * A.source n c,-scale A N] := by
  unfold path
  rw [center_source_collar]
  norm_num only [div_one]
  linarith

end VelocityDetection.ChartRouting
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothBump
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SmoothBump
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open TranslationGates SpatialCalculus

theorem second_bound (s : ℝ) : |deriv (deriv profile) s| ≤ bound :=
  exists_second_bound.choose_spec.2 s

end VelocityDetection.SmoothBump
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_BurstBlock
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.Effective.Recipe.eval_packet _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.BurstBlock
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open ChartRouting BurstSchedule Periodization SpatialCalculus
variable (A : RoutingData) (ν : ℝ)

theorem rawSource_support (q k : ℕ) (c : A.Instruction 0) (hc : A.source 0 c = q)
    (t : ℝ) (X : Coord 2) (h : rawSource A ν q k t X ≠ 0) : X ∈ chartSet := by
  have hpacket : SmoothBump.packet (radius A (k+1)) (X-initial A (k+1) q) ≠ 0 := right_ne_zero_of_mul h
  have he : initial A (k+1) q = path A (k+1) 0 c 0 := by
    rw [path_source A _ _ c (by norm_num),hc]
    rfl
  apply path_neighborhood A (k+1) 0 c (by omega) 0 X
  intro i
  have hh : |X i-initial A (k+1) q i| < radius A (k+1) :=
    lt_of_not_ge (fun hi => hpacket (SmoothBump.packet_zero (radius_pos A (k+1)) ⟨i,hi⟩))
  rw [he] at hh
  linarith [radius_pos A (k+1)]

end VelocityDetection.BurstBlock
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Prelude
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Prelude
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Stacks
variable {N b : ℕ} (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b)) (q₀ : Fin N)

theorem lookup_initial (x y : ℕ) :
    (lookup hb (table' table q₀) (initial (N := N) x y)).isSome := by
  simp only [lookup, initial, table_last, Option.isSome_some]

end VelocityDetection.Prelude
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MachineHistory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MachineHistory
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem initial_active (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    (lookup (NeZero.pos b) (table M) (initial w)).isSome :=
  Prelude.lookup_initial (NeZero.pos b) (TapeCodes.table M) 0 0 (TapeCodes.word w)

end VelocityDetection.MachineHistory
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ExpressionAlgebra
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_initialCode _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.History.config_activeOf _root_.OAI.VelocityDetection.History.config_toBox _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.Prelude.applyRule_embed _root_.OAI.VelocityDetection.Prelude.table_cast _root_.OAI.VelocityDetection.Prelude.table_last _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective.Expr
open Set Function Filter
open scoped Topology BigOperators
variable {n m : ℕ}

theorem valid_subst (e : Expr m) (v : Fin m → Expr n) {x}
    (hv : ∀ i, (v i).Valid x) (he : e.Valid (fun i => (v i).eval x)) :
    (e.subst v).Valid x := by
  induction e with
  | rat => trivial
  | var => exact hv _
  | add a b ha hb | mul a b ha hb => exact ⟨ha he.1,hb he.2⟩
  | neg a ha | flat p a ha => exact ha he
  | inv a ha =>
    refine ⟨ha he.1, ?_⟩
    change (a.subst v).eval x ≠ 0
    simpa only [eval_subst] using he.2

theorem valid_sumList (es : List (Expr n)) {x} (h : ∀ e ∈ es, e.Valid x) :
    (sumList es).Valid x := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨h _ (by simp),ih (fun _ he => h _ (by simp [he]))⟩

theorem valid_sumFin (k : ℕ) (f : Fin k → Expr n) {x} (h : ∀ i, (f i).Valid x) :
    (sumFin k f).Valid x := by
  apply valid_sumList
  intro e he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  exact h i

theorem eval_unaryD (e : Expr 1) (a : Expr n) {x}
    (h : e.Valid (fun _ => a.eval x)) :
    (e.unaryD a).eval x = deriv (fun s => e.eval (fun _ => s)) (a.eval x) := by
  rw [unaryD,eval_subst]
  symm
  convert (e.hasDerivAt_eval h 0).deriv using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  funext s
  congr 1
  funext i
  fin_cases i
  simp

theorem valid_unaryD (e : Expr 1) (a : Expr n) {x} (ha : a.Valid x)
    (he : e.Valid (fun _ => a.eval x)) : (e.unaryD a).Valid x :=
  (e.diff 0).valid_subst _ (fun _ => ha) (e.valid_diff he 0)

theorem eval_diff_curve (e : Expr n) {x} (h : e.Valid x) (i : Fin n)
    (f : ℝ → ℝ) (hf : ∀ s, e.eval (update x i s) = f s) :
    (e.diff i).eval x = deriv f (x i) := by
  rw [← (e.hasDerivAt_eval h i).deriv]
  congr 1
  funext s
  exact hf s

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective.Recipe
open Set Function Filter
open scoped Topology BigOperators
open _root_.OAI.VelocityDetection.Effective.Expr
variable {n : ℕ}

theorem valid_step (a : Expr n) {x} (ha : a.Valid x) : (step a).Valid x := by
  simp only [step,valid_div,valid_add,valid_glue,valid_sub,ha,true_and,
    eval_add,eval_glue,eval_sub,eval_lit1,valid_lit1]
  exact (Real.smoothTransition.pos_denom (a.eval x)).ne'

@[simp] theorem eval_pulse (a : Expr n) (x) :
    (pulse a).eval x = SmoothProfiles.pulse (a.eval x) := by
  rw [pulse,eval_unaryD _ _ (valid_step _ (valid_var _ _))]
  simp only [eval_step,eval_var,SmoothProfiles.pulse]

theorem valid_pulse (a : Expr n) {x} (ha : a.Valid x) : (pulse a).Valid x :=
  valid_unaryD _ _ ha (valid_step _ (valid_var _ _))

@[simp] theorem eval_windowD (a : Expr n) (x) :
    (windowD a).eval x = TranslationGates.windowD (a.eval x) := by
  simp [windowD,TranslationGates.windowD]

theorem valid_window (a : Expr n) {x} (ha : a.Valid x) : (window a).Valid x :=
  ⟨valid_step _ ⟨ha,trivial⟩,valid_step _ ⟨trivial,ha⟩⟩

theorem valid_windowD (a : Expr n) {x} (ha : a.Valid x) : (windowD a).Valid x :=
  ⟨⟨valid_pulse _ ⟨ha,trivial⟩,valid_step _ ⟨trivial,ha⟩⟩,
    ⟨valid_step _ ⟨ha,trivial⟩,valid_pulse _ ⟨trivial,ha⟩⟩⟩

theorem valid_theta (a T : Expr n) (j : ℕ) (t : Expr n) {x}
    (ha : a.Valid x) (hT : T.Valid x) (ht : t.Valid x) (h : T.eval x ≠ 0) :
    (theta a T j t).Valid x := by
  apply valid_step
  simp [ha,hT,ht,h]

theorem valid_center (a T S S' σ : Expr n) (k l : ℕ) (t : Expr n) {x}
    (ha : a.Valid x) (hT : T.Valid x) (hS : S.Valid x) (hS' : S'.Valid x)
    (hσ : σ.Valid x) (ht : t.Valid x) (h : T.eval x ≠ 0) (i) :
    (center a T S S' σ k l t i).Valid x := by
  have hh := fun j => valid_theta a T j t ha hT ht h
  fin_cases i <;> simp [center,hh,hS,hS',hσ]

@[simp] theorem eval_gate (R : Expr n) (c G X : Fin 2 → Expr n) (x) (i) :
    (gate R c G X i).eval x = TranslationGates.field (R.eval x)
      (fun j => (c j).eval x) (fun j => (G j).eval x) (fun j => (X j).eval x) i := by
  fin_cases i <;> simp [gate,TranslationGates.field_apply_zero,TranslationGates.field_apply_one]

theorem valid_gate (R : Expr n) (c G X : Fin 2 → Expr n) {x}
    (hR : R.Valid x) (hc : ∀ i, (c i).Valid x) (hG : ∀ i, (G i).Valid x)
    (hX : ∀ i, (X i).Valid x) (h : R.eval x ≠ 0) (i) :
    (gate R c G X i).Valid x := by
  have ha : ∀ i, ((X i-c i)/R).Valid x := fun i => ⟨⟨hX i,hc i⟩,hR,h⟩
  have hw := fun i => valid_window _ (ha i)
  have hd := fun i => valid_windowD _ (ha i)
  fin_cases i <;> simp [gate,hw,hd,hG,hR,h,hX,hc]

@[simp] theorem eval_impulse (t : Expr n) (p X : Fin 2 → Expr n) (x) :
    (impulse t p X).eval x = SmoothProfiles.impulse (fun i => (p i).eval x)
      (t.eval x) (fun i => (X i).eval x) := by
  simp [impulse,SmoothProfiles.impulse,SmoothProfiles.spatialPulse,Fin.prod_univ_two,mul_assoc]

theorem valid_impulse (t : Expr n) (p X : Fin 2 → Expr n) {x}
    (ht : t.Valid x) (hp : ∀ i, (p i).Valid x) (hX : ∀ i, (X i).Valid x) :
    (impulse t p X).Valid x :=
  ⟨⟨valid_pulse _ ht,valid_pulse _ ⟨⟨hX 0,hp 0⟩,trivial⟩⟩,
    valid_pulse _ ⟨⟨hX 1,hp 1⟩,trivial⟩⟩

theorem valid_packet (R : Expr n) (X : Fin 2 → Expr n) {x} (hR : R.Valid x)
    (hX : ∀ i, (X i).Valid x) (h : R.eval x ≠ 0) : (packet R X).Valid x :=
  ⟨valid_window _ ⟨trivial,hX 0,hR,h⟩,valid_window _ ⟨trivial,hX 1,hR,h⟩⟩

end VelocityDetection.Effective.Recipe
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Set Function
open scoped BigOperators Topology
variable {n : ℕ}

theorem eval_activeSum {N b B H : ℕ} (hb : 0 < b)
    (table : Fin N → Fin b → Option (Stacks.Rule (Fin N) b))
    (f : History.Active hb table B H → Expr n) (x) :
    (activeSum hb table f).eval x = ∑ c : History.Active hb table B H, (f c).eval x := by
  classical
  let g : History.Box N B H → ℝ := fun c =>
    if hp : (Stacks.lookup hb table (History.config c).tape).isSome then
      (f ⟨c,hp⟩).eval x else 0
  have he (c : History.Box N B H) :
      (if hp : (Stacks.lookup hb table (History.config c).tape).isSome then
        f ⟨c,hp⟩ else 0).eval x = g c := by
    dsimp [g]; split_ifs <;> simp
  simp only [activeSum,eval_sumFin,he]
  trans ∑ c : History.Box N B H, g c
  · simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr_set {c | (Stacks.lookup hb table (History.config c).tape).isSome}
    g (fun c => (f c).eval x) (fun c hc => by exact dite_eq_left hc) (fun c hc => by exact dite_eq_right hc)

theorem valid_activeSum {N b B H : ℕ} (hb : 0 < b)
    (table : Fin N → Fin b → Option (Stacks.Rule (Fin N) b))
    (f : History.Active hb table B H → Expr n) {x} (hf : ∀ c, (f c).Valid x) :
    (activeSum hb table f).Valid x := by
  apply valid_sumFin; intro s
  apply valid_sumFin; intro l
  apply valid_sumFin; intro r
  apply valid_sumFin; intro h
  split_ifs
  · exact hf _
  · trivial

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective.ArrayRecipe
open Set Function
open scoped BigOperators Topology
open _root_.OAI.VelocityDetection.Effective.Expr Stacks
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b)) (m : ℕ)

include hN in

theorem valid_path (n : ℕ) (c : Instruction hb table m n) {x : Fin 5 → ℝ} (hx : 0 < x 0) (i) :
    (path hb table m n c i).Valid x := by
  apply Recipe.valid_center <;> try {simp}
  have hh := Expanding.duration_ge_one hx (HistoryRouting.K_nonneg N b m) (HistoryRouting.D_ge_one hN hb) n
  simpa using (show Expanding.duration (x 0) (HistoryRouting.K N b m) (HistoryRouting.D N b) n ≠ 0 by linarith)

theorem eval_velocity (n : ℕ) (c : Instruction hb table m n) {x : Fin 5 → ℝ} (hx : 0 < x 0) (i) :
    ((path hb table m n c i).diff 1).eval x =
      deriv (RoutingArray.path (HistoryRouting.data hN hb table m) (x 0) n c) (x 1) i := by
  rw [Expr.eval_diff_curve _ (valid_path hN hb table m n c hx i) 1
    (fun s => RoutingArray.path (HistoryRouting.data hN hb table m) (x 0) n c s i) (by
      intro s; simp [eval_path hN])]
  rw [deriv_pi]
  intro j
  exact (differentiable_pi.mp ((RoutingArray.contDiff_path _ _ _ _).differentiable (by norm_num)) j).differentiableAt

theorem eval_gate (n : ℕ) (c : Instruction hb table m n) {x : Fin 5 → ℝ} (hx : 0 < x 0) (i) :
    (gate hb table m n c i).eval x = TranslationGates.field
      (Expanding.radius (x 0) (HistoryRouting.K N b m) (HistoryRouting.D N b) n)
      (RoutingArray.path (HistoryRouting.data hN hb table m) (x 0) n c (x 1))
      (deriv (RoutingArray.path (HistoryRouting.data hN hb table m) (x 0) n c) (x 1))
      ![x 2,x 3] i := by
  simp only [gate,Recipe.eval_gate,eval_radius,eval_path hN,eval_velocity hN hb table m n c hx]
  congr 1
  funext j; fin_cases j <;> rfl

include hN in

theorem valid_gate (n : ℕ) (c : Instruction hb table m n) {x : Fin 5 → ℝ} (hx : 0 < x 0) (i) :
    (gate hb table m n c i).Valid x := by
  apply Recipe.valid_gate
  · simp
  · exact valid_path hN hb table m n c hx
  · exact fun j => Expr.valid_diff _ (valid_path hN hb table m n c hx j) 1
  · intro j; fin_cases j <;> trivial
  · simp only [eval_radius]
    have h := Expanding.radius_ge_one hx (HistoryRouting.K_nonneg N b m) (HistoryRouting.D_ge_one hN hb) n
    linarith

theorem eval_stage (n : ℕ) {x : Fin 5 → ℝ} (hx : 0 < x 0) (i) :
    (stage hb table m n i).eval x = RoutingArray.stage (HistoryRouting.data hN hb table m) (x 0) n (x 1) ![x 2,x 3] i := by
  simp only [stage,eval_activeSum,eval_gate hN hb table m n _ hx,RoutingArray.stage,Finset.sum_apply]
  rfl

include hN in

theorem valid_stage (n : ℕ) {x : Fin 5 → ℝ} (hx : 0 < x 0) (i) :
    (stage hb table m n i).Valid x := valid_activeSum _ _ _ (fun c => valid_gate hN hb table m n c hx i)

theorem eval_field (L : ℕ) {x : Fin 5 → ℝ} (hx : 0 < x 0) (ht : x 1 < L) (i) :
    (field hb table m L i).eval x = RoutingArray.field (HistoryRouting.data hN hb table m) (x 0) (x 1) ![x 2,x 3] i := by
  rw [RoutingArray.field_eq_finite _ _ hx ht]
  simp only [field,eval_sumFin,eval_stage hN hb table m _ hx,Finset.sum_apply]
  simpa only [Finset.sum_apply] using (Fin.sum_univ_eq_sum_range (fun n =>
    RoutingArray.stage (HistoryRouting.data hN hb table m) (x 0) n (x 1) ![x 2,x 3] i) L)

include hN in

theorem valid_field (L : ℕ) {x : Fin 5 → ℝ} (hx : 0 < x 0) (i) :
    (field hb table m L i).Valid x := valid_sumFin _ _ (fun _ => valid_stage hN hb table m _ hx i)

end VelocityDetection.Effective.ArrayRecipe
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_RationalEvaluation
attribute [-instance] _root_.OAI.VelocityDetection.Effective.Expr.instAdd _root_.OAI.VelocityDetection.Effective.Expr.instDiv _root_.OAI.VelocityDetection.Effective.Expr.instInv _root_.OAI.VelocityDetection.Effective.Expr.instMul _root_.OAI.VelocityDetection.Effective.Expr.instNeg _root_.OAI.VelocityDetection.Effective.Expr.instOfNat _root_.OAI.VelocityDetection.Effective.Expr.instSub
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective.Ball
open Set Filter Function
open scoped Topology

theorem converges_add {a b : ℕ → Ball} {x y : ℝ} (ha : Converges a x) (hb : Converges b y) :
    Converges (fun k => (a k).add (b k)) (x+y) := by
  constructor
  · simpa only [add,Rat.cast_add] using ha.1.add hb.1
  · simpa only [add,Rat.cast_add,zero_add] using ha.2.add hb.2

theorem converges_neg {a : ℕ → Ball} {x : ℝ} (ha : Converges a x) :
    Converges (fun k => (a k).neg) (-x) := by
  exact ⟨by simpa only [neg,Rat.cast_neg] using ha.1.neg,ha.2⟩

theorem converges_mul {a b : ℕ → Ball} {x y : ℝ} (ha : Converges a x) (hb : Converges b y) :
    Converges (fun k => (a k).mul (b k)) (x*y) := by
  constructor
  · simpa only [mul,Rat.cast_mul] using ha.1.mul hb.1
  · simpa only [mul,Rat.cast_mul,Rat.cast_add,Rat.cast_abs,mul_zero,zero_add] using
      ((ha.1.abs.mul hb.2).add (hb.1.abs.mul ha.2)).add (ha.2.mul hb.2)

theorem converges_inv {a : ℕ → Ball} {x : ℝ} (ha : Converges a x) (hx : x ≠ 0) :
    Converges (fun k => (a k).inv) x⁻¹ := by
  constructor
  · simpa only [inv,Rat.cast_inv] using ha.1.inv₀ hx
  · have h := ha.2.div (ha.1.abs.mul (ha.1.abs.sub ha.2))
      (by simpa using mul_ne_zero (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hx))
    change Tendsto (fun k => ((a k).radius:ℝ) / (|((a k).center:ℝ)| *
      (|((a k).center:ℝ)| - ((a k).radius:ℝ)))) atTop (𝓝 (0/(|x| *(|x|-0)))) at h
    simpa only [inv,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_abs,zero_div] using h

theorem eventually_invSafe {a : ℕ → Ball} {x : ℝ} (ha : Converges a x) (hx : x ≠ 0) :
    ∀ᶠ k in atTop, (a k).invSafe = true := by
  have h := (ha.1.abs.sub ha.2).eventually_const_lt (show (0:ℝ) < |x|-0 by simpa using abs_pos.mpr hx)
  filter_upwards [h] with k hk
  simp only [invSafe,decide_eq_true_eq]
  have : (a k).radius.cast < |((a k).center:ℝ)| := by linarith
  exact_mod_cast this

theorem converges_flat (p : Poly) {a : ℕ → Ball} {x : ℝ} (ha : Converges a x) :
    Converges (fun k => (a k).flat p k) (Effective.flat p x) := by
  have hr := flatRound_radius_tendsto p ha.1
  have hf : Tendsto (fun k => Effective.flat p ((a k).center:ℝ)) atTop (𝓝 (Effective.flat p x)) :=
    (contDiff_flat p).continuous.continuousAt.tendsto.comp ha.1
  have hc : Tendsto (fun k => ((flatRound p (a k).center k).center:ℝ)) atTop (𝓝 (Effective.flat p x)) := by
    apply tendsto_of_tendsto_of_dist hf
    apply squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hr
    simpa only [Real.dist_eq] using (flatRound_certifies p (a k).center k).2
  refine ⟨hc,?_⟩
  simpa only [flat,Rat.cast_add,Rat.cast_mul,mul_zero,zero_add] using
    (hr.add (ha.2.const_mul (polyBound (nextPoly p):ℝ)))

end VelocityDetection.Effective.Ball
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Set Filter Function
open scoped Topology
variable {n : ℕ}

theorem round_certifies (e : Expr n) {a : Fin n → Ball} {x : Fin n → ℝ}
    (ha : ∀ i, (a i).Certifies (x i)) (k : ℕ) (hs : e.safe a k = true) :
    (e.round a k).Certifies (e.eval x) := by
  induction e with
  | rat q => exact Ball.certifies_atom q
  | var i => exact ha i
  | add e f he hf => exact Ball.certifies_add (he (Bool.and_eq_true_iff.mp hs).1) (hf (Bool.and_eq_true_iff.mp hs).2)
  | neg e he => exact Ball.certifies_neg (he hs)
  | mul e f he hf => exact Ball.certifies_mul (he (Bool.and_eq_true_iff.mp hs).1) (hf (Bool.and_eq_true_iff.mp hs).2)
  | inv e he => exact Ball.certifies_inv (he (Bool.and_eq_true_iff.mp hs).1) (Bool.and_eq_true_iff.mp hs).2
  | flat p e he => exact Ball.certifies_flat p (he hs) k

theorem round_converges (e : Expr n) {a : ℕ → Fin n → Ball} {x : Fin n → ℝ}
    (ha : ∀ i, Ball.Converges (fun k => a k i) (x i)) (hv : e.Valid x) :
    Ball.Converges (fun k => e.round (a k) k) (e.eval x) ∧
      ∀ᶠ k in atTop, e.safe (a k) k = true := by
  induction e with
  | rat q => exact ⟨Ball.converges_atom q,Eventually.of_forall (fun _ => rfl)⟩
  | var i => exact ⟨ha i,Eventually.of_forall (fun _ => rfl)⟩
  | add e f he hf | mul e f he hf =>
    obtain ⟨hec,hes⟩ := he hv.1
    obtain ⟨hfc,hfs⟩ := hf hv.2
    constructor
    · first | exact Ball.converges_add hec hfc | exact Ball.converges_mul hec hfc
    · filter_upwards [hes,hfs] with k hk hk'
      exact Bool.and_eq_true_iff.mpr ⟨hk,hk'⟩
  | neg e he =>
    obtain ⟨hc,hs⟩ := he hv
    exact ⟨Ball.converges_neg hc,hs⟩
  | flat p e he =>
    obtain ⟨hc,hs⟩ := he hv
    exact ⟨Ball.converges_flat p hc,hs⟩
  | inv e he =>
    obtain ⟨hc,hs⟩ := he hv.1
    refine ⟨Ball.converges_inv hc hv.2,?_⟩
    filter_upwards [hs,Ball.eventually_invSafe hc hv.2] with k hk hk'
    exact Bool.and_eq_true_iff.mpr ⟨hk,hk'⟩

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology

theorem coordinateD_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : f =ᶠ[𝓝 x] g) (i : Fin n) : coordinateD i f x = coordinateD i g x := by
  have hc : Continuous (fun s : ℝ => update x i s) := continuous_const.update i continuous_id
  have ht : Tendsto (fun s : ℝ => update x i s) (𝓝 (x i)) (𝓝 x) := by
    simpa only [update_eq_self] using hc.continuousAt.tendsto (x := x i)
  exact (h.comp_tendsto ht).deriv_eq

theorem mixedD_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : f =ᶠ[𝓝 x] g) (is : List (Fin n)) : mixedD is f x = mixedD is g x := by
  induction is generalizing f g with
  | nil => exact h.self_of_nhds
  | cons i is ih =>
    apply ih
    exact h.eventually_nhds.mono (fun _ hy => coordinateD_congr hy i)

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Set Filter Function
open scoped Topology
variable {n : ℕ}

theorem coordinateD_eval {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) (i : Fin n) :
    coordinateD i (fun y => e.eval y) x = (e.diff i).eval x :=
  (e.hasDerivAt_eval h i).deriv

theorem mixedD_eval {x : Fin n → ℝ} (e : Expr n) (h : e.Valid x) (is : List (Fin n)) :
    mixedD is (fun y => e.eval y) x = (e.jet is).eval x := by
  induction is generalizing e with
  | nil => rfl
  | cons i is ih =>
    change mixedD is (coordinateD i (fun y => e.eval y)) x = (jet is (e.diff i)).eval x
    rw [mixedD_congr ((e.valid_eventually h).mono (fun y hy => e.coordinateD_eval hy i)) is]
    exact ih _ (e.valid_diff h i)

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology

theorem accuracy_nonneg (k : ℕ) : 0 ≤ accuracy k := by unfold accuracy; positivity

theorem accuracy_tendsto : Tendsto (fun k => (accuracy k:ℝ)) atTop (𝓝 0) := by
  simpa only [accuracy,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1))

theorem inputBall_certifies {n : ℕ} {q : Fin n → ℕ → ℚ} {x : Fin n → ℝ}
    (hq : Names q x) (k : ℕ) (i : Fin n) : (inputBall q k i).Certifies (x i) :=
  ⟨accuracy_nonneg k,hq i k⟩

theorem inputBall_converges {n : ℕ} {q : Fin n → ℕ → ℚ} {x : Fin n → ℝ}
    (hq : Names q x) (i : Fin n) : Ball.Converges (fun k => inputBall q k i) (x i) := by
  refine ⟨?_,accuracy_tendsto⟩
  apply tendsto_of_tendsto_of_dist tendsto_const_nhds
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => by simpa only [Real.dist_eq,inputBall] using hq i k)
    accuracy_tendsto

theorem trial_correct {n : ℕ} (e : Expr n) (is : List (Fin n))
    {q : Fin n → ℕ → ℚ} {x : Fin n → ℝ} (hq : Names q x) (he : e.Valid x)
    (ε : ℚ) (k : ℕ) {r : ℚ} (h : trial e is q ε k = some r) :
    |mixedD is (fun y => e.eval y) x-(r:ℝ)| ≤ (ε:ℝ) := by
  dsimp only [trial] at h
  split_ifs at h with ht
  · have hh := Bool.and_eq_true_iff.mp ht
    have hp : ((e.jet is).round (inputBall q k) k).radius ≤ ε := of_decide_eq_true hh.2
    cases Option.some.inj h
    rw [e.mixedD_eval he is]
    exact ((e.jet is).round_certifies (inputBall_certifies hq k) k hh.1).2.trans
      (by exact_mod_cast hp)

theorem trial_terminates {n : ℕ} (e : Expr n) (is : List (Fin n))
    {q : Fin n → ℕ → ℚ} {x : Fin n → ℝ} (hq : Names q x) (he : e.Valid x)
    {ε : ℚ} (hε : 0 < ε) : ∃ k r, trial e is q ε k = some r := by
  obtain ⟨hc,hs⟩ := (e.jet is).round_converges (inputBall_converges hq) (e.valid_jet he is)
  have hh := hc.2.eventually_lt_const (show (0:ℝ) < (ε:ℝ) by exact_mod_cast hε)
  obtain ⟨k,hk,hke⟩ := (hs.and hh).exists
  refine ⟨k,((e.jet is).round (inputBall q k) k).center,?_⟩
  have hp : ((e.jet is).round (inputBall q k) k).radius ≤ ε := by exact_mod_cast hke.le
  simp only [trial,hk,decide_eq_true hp,Bool.true_and,ite_true, if_true]

end VelocityDetection.Effective
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ChartExpressions
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_initialCode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective.ChartRecipe
open Set Function ArrayRecipe
open scoped BigOperators Topology
open VelocityDetection.Effective.Expr
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Stacks.Rule (Fin N) b)) (m : ℕ)

theorem valid_path (P n : ℕ) (c : Instruction hb table m n) (x : Fin 5 → ℝ) (i) :
    (path hb table m P n c i).Valid x := by
  refine ⟨trivial,?_⟩
  apply Recipe.valid_center <;> simp

theorem eval_velocity (P n : ℕ) (c : Instruction hb table m n) (x : Fin 5 → ℝ) (i) :
    ((path hb table m P n c i).diff 1).eval x =
      deriv (ChartRouting.path (HistoryRouting.data hN hb table m) P n c) (x 1) i := by
  rw [Expr.eval_diff_curve _ (valid_path hb table m P n c x i) 1
    (fun s => ChartRouting.path (HistoryRouting.data hN hb table m) P n c s i) (by
      intro s; simp [eval_path hN])]
  rw [deriv_pi]
  intro j
  exact (differentiable_pi.mp ((ChartRouting.contDiff_path _ _ _ _).differentiable (by norm_num)) j).differentiableAt

theorem eval_gate (P n : ℕ) (c : Instruction hb table m n) (x : Fin 5 → ℝ) (i) :
    (gate hb table m P n c i).eval x = TranslationGates.field
      (ChartRouting.radius (HistoryRouting.data hN hb table m) P)
      (ChartRouting.path (HistoryRouting.data hN hb table m) P n c (x 1))
      (deriv (ChartRouting.path (HistoryRouting.data hN hb table m) P n c) (x 1)) ![x 2,x 3] i := by
  simp only [gate,Recipe.eval_gate,eval_rat,cast_radius hN hb table,eval_path hN,eval_velocity hN]
  congr 1; funext j; fin_cases j <;> rfl

include hN hb table in

theorem valid_gate (P n : ℕ) (c : Instruction hb table m n) (x : Fin 5 → ℝ) (i) :
    (gate hb table m P n c i).Valid x := by
  apply Recipe.valid_gate
  · trivial
  · exact valid_path hb table m P n c x
  · exact fun j => Expr.valid_diff _ (valid_path hb table m P n c x j) 1
  · intro j; fin_cases j <;> trivial
  · simpa only [eval_rat,cast_radius hN hb table] using (ChartRouting.radius_pos (HistoryRouting.data hN hb table m) P).ne'

theorem eval_stage (P n : ℕ) (x : Fin 5 → ℝ) (i) :
    (stage hb table m P n i).eval x = ChartRouting.stage (HistoryRouting.data hN hb table m) P n (x 1) ![x 2,x 3] i := by
  simp only [stage,eval_activeSum,eval_gate hN,ChartRouting.stage,Finset.sum_apply]
  rfl

include hN hb table in

theorem valid_stage (P n : ℕ) (x : Fin 5 → ℝ) (i) :
    (stage hb table m P n i).Valid x := valid_activeSum _ _ _ (fun c => valid_gate hN hb table m P n c x i)

theorem eval_prefix (P : ℕ) (x : Fin 5 → ℝ) (i) :
    (prefixCode hb table m P i).eval x = ChartRouting.finiteField (HistoryRouting.data hN hb table m) P (x 1) ![x 2,x 3] i := by
  simp only [prefixCode,eval_sumFin,eval_stage hN,ChartRouting.finiteField,Finset.sum_apply]
  exact Fin.sum_univ_eq_sum_range (fun n => ChartRouting.stage (HistoryRouting.data hN hb table m) P n (x 1) ![x 2,x 3] i) P

include hN hb table in

theorem valid_prefix (P : ℕ) (x : Fin 5 → ℝ) (i) :
    (prefixCode hb table m P i).Valid x := valid_sumFin _ _ (fun _ => valid_stage hN hb table m P _ x i)

include hN hb table in

theorem valid_duration (k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) :
    (duration N b m SmoothBump.bound k).Valid x := by
  have hh := BurstSchedule.lapBound_pos (HistoryRouting.data hN hb table m) k
  dsimp only [BurstSchedule.lapBound] at hh
  simp only [duration,valid_div,valid_mul,valid_add,valid_rat,valid_lit1,valid_lit3,valid_var,
    eval_mul,eval_add,eval_rat,eval_var,eval_lit1,eval_lit3,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_natCast,Rat.cast_ofNat,cast_radius hN hb table,true_and]
  positivity

include hN hb table in

theorem valid_localTime (k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) :
    (localTime N b m SmoothBump.bound k).Valid x :=
  ⟨⟨trivial,trivial⟩,valid_duration hN hb table m k hx,by
    simpa [eval_duration hN hb table] using (BurstSchedule.duration_pos (HistoryRouting.data hN hb table m) (x 0) hx k).ne'⟩

include hN hb table in

theorem valid_weight (k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) :
    (weight N b m SmoothBump.bound k).Valid x := by
  have ht := valid_localTime hN hb table m k hx
  exact ⟨Recipe.valid_step _ ⟨trivial,ht⟩,Recipe.valid_step _ ⟨⟨trivial,ht⟩,trivial⟩⟩

include hN hb table in

theorem valid_clock (k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) :
    (clock N b m SmoothBump.bound k).Valid x := by
  have ht := valid_localTime hN hb table m k hx
  exact ⟨trivial,Recipe.valid_step _ ⟨⟨trivial,ht⟩,trivial⟩,Recipe.valid_step _ ⟨⟨trivial,ht⟩,trivial⟩⟩

theorem eval_weightD (k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) :
    ((weight N b m SmoothBump.bound k).diff 1).eval x =
      deriv (BurstSchedule.weight (HistoryRouting.data hN hb table m) (x 0) k) (x 1) := by
  apply Expr.eval_diff_curve _ (valid_weight hN hb table m k hx) 1
  intro s; simp [eval_weight hN hb table]

theorem eval_clockD (k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) :
    ((clock N b m SmoothBump.bound k).diff 1).eval x =
      deriv (BurstSchedule.clock (HistoryRouting.data hN hb table m) (x 0) k) (x 1) := by
  apply Expr.eval_diff_curve _ (valid_clock hN hb table m k hx) 1
  intro s; simp [eval_clock hN hb table]

theorem eval_rawField (k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) (i) :
    (rawField hb table m SmoothBump.bound k i).eval x =
      BurstBlock.rawField (HistoryRouting.data hN hb table m) (x 0) k (x 1) ![x 2,x 3] i := by
  simp [rawField,eval_clockD hN hb table m _ hx,eval_prefix hN,eval_clock hN hb table,
    BurstBlock.rawField,smul_eq_mul]

include hN hb table in

theorem valid_rawField (k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) (i) :
    (rawField hb table m SmoothBump.bound k i).Valid x := by
  refine ⟨Expr.valid_diff _ (valid_clock hN hb table m k hx) 1,?_⟩
  apply Expr.valid_subst
  · intro j; fin_cases j <;> try {exact True.intro}
    exact valid_clock hN hb table m k hx
  · exact valid_prefix hN hb table m _ _ _

theorem eval_rawSource (q k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) :
    (rawSource (N:=N) (b:=b) m SmoothBump.bound q k).eval x =
      BurstBlock.rawSource (HistoryRouting.data hN hb table m) (x 0) q k (x 1) ![x 2,x 3] := by
  simp only [rawSource,eval_mul,eval_weightD hN hb table m _ hx,Recipe.eval_packet,
    eval_rat,cast_radius hN hb table,eval_sub,eval_initial hN hb table,BurstBlock.rawSource]
  congr 2; funext j; fin_cases j <;> rfl

include hN hb table in

theorem valid_rawSource (q k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) :
    (rawSource (N:=N) (b:=b) m SmoothBump.bound q k).Valid x := by
  refine ⟨Expr.valid_diff _ (valid_weight hN hb table m k hx) 1,?_⟩
  apply Recipe.valid_packet
  · trivial
  · intro j; fin_cases j <;> exact ⟨trivial,trivial⟩
  · simpa only [eval_rat,cast_radius hN hb table] using (ChartRouting.radius_pos (HistoryRouting.data hN hb table m) (k+1)).ne'

end VelocityDetection.Effective.ChartRecipe
end

noncomputable section
namespace VelocityDetection.Effective
open Set Function
open scoped Topology BigOperators
open VelocityDetection.Effective.Expr ArrayRecipe

theorem latticeIndex_mem (R : ℕ) (j : Fin (2*R+1) × Fin (2*R+1)) :
    latticeIndex R j ∈ Periodization.box R := by
  have h1 := j.1.isLt
  have h2 := j.2.isLt
  apply Finset.mem_Icc.mpr
  constructor <;> intro i <;> fin_cases i <;> dsimp [latticeIndex] <;> omega

theorem latticeIndex_injective (R : ℕ) : Function.Injective (latticeIndex R) := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  dsimp [latticeIndex] at h0 h1
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem latticeIndex_surjective (R : ℕ) (k : Fin 2 → ℤ)
    (hk : k ∈ Periodization.box R) : ∃ j, latticeIndex R j = k := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  have hn (i) : 0 ≤ k i+(R:ℤ) := by have := hl i; dsimp at this; omega
  have hu' (i) : (k i+(R:ℤ)).toNat < 2*R+1 := by
    have := hu i; dsimp at this; omega
  refine ⟨(⟨(k 0+R).toNat,hu' 0⟩,⟨(k 1+R).toNat,hu' 1⟩),?_⟩
  funext i
  fin_cases i <;> dsimp [latticeIndex] <;> rw [Int.toNat_of_nonneg (hn _)] <;> omega

theorem sum_lattice {E : Type*} [AddCommMonoid E] (R : ℕ) (g : (Fin 2 → ℤ) → E) :
    (∑ i : Fin (2*R+1), ∑ j : Fin (2*R+1), g (latticeIndex R (i,j))) =
      ∑ k ∈ Periodization.box R, g k := by
  classical
  trans ∑ j : Fin (2*R+1) × Fin (2*R+1), g (latticeIndex R j)
  · exact (Fintype.sum_prod_type (fun j => g (latticeIndex R j))).symm
  apply Finset.sum_bij (fun j _ => latticeIndex R j)
  · exact fun j _ => latticeIndex_mem R j
  · exact fun _ _ _ _ h => latticeIndex_injective R h
  · intro k hk
    obtain ⟨j,hj⟩ := latticeIndex_surjective R k hk
    exact ⟨j,Finset.mem_univ _,hj⟩
  · intro _ _; rfl

theorem eval_periodize (R : ℕ) (e : Code) (x : Fin 5 → ℝ) :
    (periodize R e).eval x = ∑ k ∈ Periodization.box R, e.eval (shifted x k) := by
  simp only [periodize,eval_sumFin,eval_subst]
  rw [← sum_lattice]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  funext r; fin_cases r <;> simp [shifted,latticeIndex]

theorem valid_periodize (R : ℕ) (e : Code) (x : Fin 5 → ℝ)
    (he : ∀ k : Fin 2 → ℤ, e.Valid (shifted x k)) : (periodize R e).Valid x := by
  apply valid_sumFin
  intro i
  apply valid_sumFin
  intro j
  apply valid_subst
  · intro r; fin_cases r <;> simp
  · convert he (latticeIndex R (i,j)) using 1
    all_goals try with_reducible_and_instances rfl
    funext r; fin_cases r <;> simp [shifted,latticeIndex]

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.ChartRecipe
open Set Function
open scoped Topology BigOperators
open VelocityDetection.Effective.Expr ArrayRecipe
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Stacks.Rule (Fin N) b)) (m : ℕ)

private theorem chartBound {X : Coord 2} (hX : X ∈ ChartRouting.chartSet) (i) : |X i| ≤ 1 := by
  obtain ⟨h0,h1⟩ := ChartRouting.chartSet_interior hX i
  rw [abs_of_pos h0]; exact h1.le

theorem eval_fieldBlock (R k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0)
    (hR : ‖![x 2,x 3]‖+1 < R) (i : Fin 2) :
    (fieldBlock hb table m SmoothBump.bound R k i).eval x =
      BurstBlock.field (HistoryRouting.data hN hb table m) (x 0) k (x 1) ![x 2,x 3] i := by
  have hf : ∀ t X, ChartRouting.finiteField (HistoryRouting.data hN hb table m) (k+1) t X ≠ 0 →
      ∀ j, |X j| ≤ 1 := fun t X h => chartBound (ChartRouting.prefix_support _ _ t X h)
  have he := Periodization.extend_finite hf hR
    (BurstSchedule.clock (HistoryRouting.data hN hb table m) (x 0) k (x 1))
  simp only [fieldBlock,eval_periodize]
  simp only [BurstBlock.field,ChartRouting.periodicPrefix,he,Finset.smul_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [eval_rawField hN hb table m k (by simpa [shifted] using hx)]
  rfl

theorem eval_sourceBlock (q R k : ℕ) (c : Instruction hb table m 0)
    (hc : History.sourceAddress hb table c = q) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0)
    (hR : ‖![x 2,x 3]‖+1 < R) :
    (sourceBlock N b m SmoothBump.bound q R k).eval x =
      BurstBlock.source (HistoryRouting.data hN hb table m) (x 0) q k (x 1) ![x 2,x 3] := by
  have hf : ∀ t X, BurstBlock.rawSource (HistoryRouting.data hN hb table m) (x 0) q k t X ≠ 0 →
      ∀ j, |X j| ≤ 1 := fun t X h => chartBound (BurstBlock.rawSource_support _ _ q k c hc t X h)
  rw [sourceBlock,eval_periodize,BurstBlock.source,Periodization.extend_finite hf hR]
  apply Finset.sum_congr rfl
  intro l _
  rw [eval_rawSource hN hb table m q k (by simpa [shifted] using hx)]
  congr 1
  funext r; fin_cases r <;> rfl

include hN in

theorem valid_fieldBlock (R k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) (i) :
    (fieldBlock hb table m SmoothBump.bound R k i).Valid x := by
  apply valid_periodize
  intro l
  exact valid_rawField hN hb table m k (by simpa [shifted] using hx) i

include hN hb table in

theorem valid_sourceBlock (q R k : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) :
    (sourceBlock N b m SmoothBump.bound q R k).Valid x := by
  apply valid_periodize
  intro l
  exact valid_rawSource hN hb table m q k (by simpa [shifted] using hx)

theorem eval_field (R L : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) (ht : x 1 < L)
    (hR : ‖![x 2,x 3]‖+1 < R) (i : Fin 2) :
    (field hb table m SmoothBump.bound R L i).eval x =
      BurstTotal.field (HistoryRouting.data hN hb table m) (x 0) (x 1) ![x 2,x 3] i := by
  have he := congrFun (TimeBlocks.eq_finite
    (BurstTotal.fieldFamily (HistoryRouting.data hN hb table m) (x 0) hx)
    (by linarith : x 1 ≤ (L:ℝ)+1)) ![x 2,x 3]
  change BurstTotal.field _ _ _ _ = _ at he
  rw [he]
  simp only [field,eval_sumFin,eval_fieldBlock hN hb table m _ _ hx hR,TimeBlocks.finiteSum,Finset.sum_apply]
  exact Fin.sum_univ_eq_sum_range (fun k => BurstBlock.field (HistoryRouting.data hN hb table m)
    (x 0) k (x 1) ![x 2,x 3] i) L

theorem eval_source (q R L : ℕ) (c : Instruction hb table m 0)
    (hc : History.sourceAddress hb table c = q) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) (ht : x 1 < L)
    (hR : ‖![x 2,x 3]‖+1 < R) :
    (source N b m SmoothBump.bound q R L).eval x =
      BurstTotal.source (HistoryRouting.data hN hb table m) (x 0) q (x 1) ![x 2,x 3] := by
  have he := congrFun (TimeBlocks.eq_finite
    (BurstTotal.sourceFamily (HistoryRouting.data hN hb table m) (x 0) hx q)
    (by linarith : x 1 ≤ (L:ℝ)+1)) ![x 2,x 3]
  change BurstTotal.source _ _ _ _ _ = _ at he
  rw [he]
  simp only [source,eval_sumFin,eval_sourceBlock hN hb table m q _ _ c hc hx hR,TimeBlocks.finiteSum]
  exact Fin.sum_univ_eq_sum_range (fun k => BurstBlock.source (HistoryRouting.data hN hb table m)
    (x 0) q k (x 1) ![x 2,x 3]) L

include hN in

theorem valid_field (R L : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) (i) :
    (field hb table m SmoothBump.bound R L i).Valid x :=
  valid_sumFin _ _ (fun _ => valid_fieldBlock hN hb table m _ _ hx i)

include hN hb table in

theorem valid_source (q R L : ℕ) {x : Fin 5 → ℝ} (hx : 0 ≤ x 0) :
    (source N b m SmoothBump.bound q R L).Valid x :=
  valid_sumFin _ _ (fun _ => valid_sourceBlock hN hb table m _ _ _ hx)

end VelocityDetection.Effective.ChartRecipe
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe JointCalculus

theorem point_hasDerivAt (x : Fin 5 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s => point (update x (axis j) s)) (direction j) (x (axis j)) := by
  fin_cases j
  · simpa [point,axis,direction] using
      ((hasDerivAt_id (x 1)).prodMk (hasDerivAt_const (x 1) ![x 2,x 3]))
  · convert (hasDerivAt_const (x 2) (x 1)).prodMk (hasDerivAt_update ![x 2,x 3] 0 (x 2)) using 1
    all_goals try with_reducible_and_instances rfl
    funext s
    apply Prod.ext
    · simp [point,axis]
    · ext i; fin_cases i <;> simp [point,axis]
    · rfl
    · rfl
  · convert (hasDerivAt_const (x 3) (x 1)).prodMk (hasDerivAt_update ![x 2,x 3] 1 (x 3)) using 1
    all_goals try with_reducible_and_instances rfl
    funext s
    apply Prod.ext
    · simp [point,axis]
    · ext i; fin_cases i <;> simp [point,axis]
    · rfl
    · rfl

theorem coordinateD_pull (f : ℝ → (ℝ × Coord 2) → ℝ) (x : Fin 5 → ℝ)
    (hf : ContDiff ℝ ∞ (f (x 0))) (j : Fin 3) :
    coordinateD (axis j) (pull f) x = dAlong (direction j) (f (x 0)) (point x) := by
  have hd := (hf.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (point (update x (axis j) (x (axis j))))).hasFDerivAt.comp_hasDerivAt (x (axis j))
    (point_hasDerivAt x j)
  simpa only [coordinateD,pull,update_axis_zero,comp_def,dAlong,update_eq_self] using hd.deriv

theorem coordinateDD_pull (f : ℝ → (ℝ × Coord 2) → ℝ) (x : Fin 5 → ℝ)
    (hx : 0 < x 0) (hf : ∀ ν > 0, ContDiff ℝ ∞ (f ν)) (j : Fin 3) :
    coordinateD (axis j) (coordinateD (axis j) (pull f)) x =
      dAlong (direction j) (dAlong (direction j) (f (x 0))) (point x) := by
  have hh : coordinateD (axis j) (pull f) =ᶠ[𝓝 x]
      pull (fun ν => dAlong (direction j) (f ν)) := by
    have hp : ∀ᶠ y : Fin 5 → ℝ in 𝓝 x, 0 < y 0 :=
      (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hx
    exact hp.mono (fun y hy => coordinateD_pull f y (hf (y 0) hy) j)
  rw [coordinateD_congr hh]
  exact coordinateD_pull _ x (contDiff_dAlong _ (hf (x 0) hx)) j

end VelocityDetection.Effective
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MachineTorus
attribute [-simp] _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ArrayRecipe.eval_sign _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_radius _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_scale _root_.OAI.VelocityDetection.Effective.ChartRecipe.cast_targetHeight _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_clock _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_duration _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_initial _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_localTime _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_path _root_.OAI.VelocityDetection.Effective.ChartRecipe.eval_weight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MachineTorus
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators
open Turing Stacks ChartRouting
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem trace_active (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    (correctnessTrace M w).stopped 0 = false := by
  change (lookup (NeZero.pos b) (MachineHistory.table M) (MachineHistory.initial w)).isNone = false
  simpa using MachineHistory.initial_active M w

end VelocityDetection.MachineTorus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ForceExpressions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe JointCalculus

theorem valid_residualCode (a : Fin 2 → Code) {x : Fin 5 → ℝ} (ha : ∀ i, (a i).Valid x) (i) :
    (residualCode a i).Valid x := by
  simp only [residualCode,valid_sub,valid_add,valid_mul,valid_var,true_and]
  exact ⟨⟨⟨valid_diff _ (ha i) _,ha 0,valid_diff _ (ha i) _⟩,ha 1,valid_diff _ (ha i) _⟩,
    valid_diff _ (valid_diff _ (ha i) _) _,valid_diff _ (valid_diff _ (ha i) _) _⟩

theorem eval_residualCode (a : Fin 2 → Code) (f : ℝ → VectorField 2)
    (hf : ∀ ν > 0, ContDiff ℝ ∞ (uncurry (f ν))) {x : Fin 5 → ℝ} (hx : 0 < x 0)
    (ha : ∀ i, (a i).Valid x)
    (he : ∀ i, (fun y => (a i).eval y) =ᶠ[𝓝 x]
      pull (fun ν p => f ν p.1 p.2 i)) (i) :
    (residualCode a i).eval x = residual (x 0) (uncurry (f (x 0))) (point x) i := by
  have hi (ν : ℝ) (hν : 0 < ν) (k : Fin 2) : ContDiff ℝ ∞ (fun p : ℝ × Coord 2 => f ν p.1 p.2 k) :=
    (contDiff_apply ℝ ℝ k).comp (hf ν hν)
  have hd (j : Fin 3) : ((a i).diff (axis j)).eval x =
      dAlong (direction j) (fun p : ℝ × Coord 2 => f (x 0) p.1 p.2 i) (point x) := by
    rw [← coordinateD_eval _ (ha i),coordinateD_congr (he i)]
    exact coordinateD_pull _ _ (hi _ hx i) j
  have hdd (j : Fin 3) : (((a i).diff (axis j)).diff (axis j)).eval x =
      dAlong (direction j) (dAlong (direction j) (fun p : ℝ × Coord 2 => f (x 0) p.1 p.2 i)) (point x) := by
    calc
      _ = mixedD [axis j,axis j] (fun y => (a i).eval y) x := (mixedD_eval _ (ha i) _).symm
      _ = mixedD [axis j,axis j] (pull (fun ν p => f ν p.1 p.2 i)) x := mixedD_congr (he i) _
      _ = _ := coordinateDD_pull _ _ hx (fun ν hν => hi ν hν i) j
  have h1 := hd 0
  have h2 := hd 1
  have h3 := hd 2
  have h22 := hdd 1
  have h33 := hdd 2
  simp [axis,direction] at h1 h2 h3 h22 h33
  simp only [residualCode,eval_sub,eval_add,eval_mul,eval_var,h1,h2,h3,h22,h33]
  have h0 : (a 0).eval x = pull (fun ν p => f ν p.1 p.2 0) x := (he 0).self_of_nhds
  have hv1 : (a 1).eval x = pull (fun ν p => f ν p.1 p.2 1) x := (he 1).self_of_nhds
  rw [h0,hv1]
  rfl

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.ArrayRecipe
open Set Filter Function Turing
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe JointCalculus

@[simp] theorem eval_source (N b m q : ℕ) (x : Fin 5 → ℝ) :
    (source N b m q).eval x = SmoothProfiles.impulse
      ![Expanding.spacing (x 0) (HistoryRouting.K N b m) (HistoryRouting.D N b) 0*q,
        -Expanding.spacing (x 0) (HistoryRouting.K N b m) (HistoryRouting.D N b) 0]
      (x 1) ![x 2,x 3] := by
  simp only [source,Recipe.eval_impulse,eval_initialCode,eval_var]
  rfl

theorem valid_source (N b m q : ℕ) (x : Fin 5 → ℝ) : (source N b m q).Valid x := by
  apply Recipe.valid_impulse
  · trivial
  · intro i; fin_cases i <;> simp [initialCode]
  · intro i; fin_cases i <;> trivial

end VelocityDetection.Effective.ArrayRecipe
end

noncomputable section
namespace VelocityDetection.Effective.MachineRecipe
open Set Filter Function Turing
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe JointCalculus
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem good_open (d : Domain) (R L : ℕ) : IsOpen {x | Good d R L x} := by
  have hs : Continuous (fun x : Fin 5 → ℝ => (![x 2,x 3] : Coord 2)) := by
    apply continuous_pi; intro i; fin_cases i <;> fun_prop
  by_cases hd : d = .torus
  · subst d
    simp only [Good,true_implies]
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 1) continuous_const).inter
        (isOpen_lt (hs.norm.add_const 1) continuous_const))
  · simp only [Good,hd,false_implies,and_true]
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 1) continuous_const)

theorem valid_field (d : Domain) (R L : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) {x : Fin 5 → ℝ} (hx : 0 < x 0) (i) :
    (field d SmoothBump.bound R L M w i).Valid x := by
  cases d
  · exact ChartRecipe.valid_field (by omega : 0 < N+1) _ _ _ _ _ hx.le i
  · exact ArrayRecipe.valid_field (by omega : 0 < N+1) _ _ _ _ hx i

theorem valid_source (d : Domain) (R L : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) {x : Fin 5 → ℝ} (hx : 0 < x 0) :
    (source (N:=N) d SmoothBump.bound R L w).Valid x := by
  cases d
  · exact ChartRecipe.valid_source (by omega : 0 < N+1) (NeZero.pos b) (MachineHistory.table M) _ _ _ _ hx.le
  · exact ArrayRecipe.valid_source _ _ _ _ x

theorem valid_force (d : Domain) (R L : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) {x : Fin 5 → ℝ} (hx : 0 < x 0) (i) :
    (force d SmoothBump.bound R L M w i).Valid x := by
  fin_cases i
  · exact valid_residualCode _ (valid_field d R L M w hx) 0
  · exact valid_residualCode _ (valid_field d R L M w hx) 1
  · exact valid_source d R L M w hx

theorem eval_field (d : Domain) (R L : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) {x : Fin 5 → ℝ} (hx : Good d R L x) (i) :
    (field d SmoothBump.bound R L M w i).eval x =
      analyticField d (x 0) M w (x 1) ![x 2,x 3] i := by
  cases d
  · exact ChartRecipe.eval_field (by omega : 0 < N+1) _ _ _ R L hx.1.le hx.2.1 (hx.2.2 rfl) i
  · exact ArrayRecipe.eval_field (by omega : 0 < N+1) _ _ _ L hx.1 hx.2.1 i

theorem field_germ (d : Domain) (R L : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) {x : Fin 5 → ℝ} (hx : Good d R L x) (i) :
    (fun y => (field d SmoothBump.bound R L M w i).eval y) =ᶠ[𝓝 x]
      pull (fun ν p => analyticField d ν M w p.1 p.2 i) :=
  (show ∀ᶠ y in 𝓝 x, Good d R L y from (good_open d R L).mem_nhds hx).mono (fun _ hy => eval_field d R L M w hy i)

theorem eval_source (d : Domain) (R L : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) {x : Fin 5 → ℝ} (hx : Good d R L x) :
    (source (N:=N) d SmoothBump.bound R L w).eval x =
      analyticForce d (x 0) M w (x 1) ![x 2,x 3,x 4] 2 := by
  cases d
  · let tr := MachineTorus.correctnessTrace M w
    exact ChartRecipe.eval_source (by omega : 0 < N+1) (NeZero.pos b) (MachineHistory.table M) w.length
      _ R L (tr.instruction 0 (MachineTorus.trace_active M w))
      (tr.source_eq 0 (MachineTorus.trace_active M w)) hx.1.le hx.2.1 (hx.2.2 rfl)
  · exact ArrayRecipe.eval_source _ _ _ _ x

theorem eval_force (d : Domain) (R L : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) {x : Fin 5 → ℝ} (hx : Good d R L x) (i) :
    (force d SmoothBump.bound R L M w i).eval x =
      forceFunction (fun ν => analyticForce d ν M w) i x := by
  have hh (ν : ℝ) (hν : 0 < ν) : ContDiff ℝ ∞ (uncurry (analyticField d ν M w)) := by
    cases d
    · exact BurstTotal.contDiff_field _ ν hν.le
    · exact RoutingArray.contDiff_field _ ν hν
  have he (j : Fin 2) := eval_residualCode (field d SmoothBump.bound R L M w)
    (fun ν => analyticField d ν M w) hh hx.1 (valid_field d R L M w hx.1)
    (field_germ d R L M w hx) j
  fin_cases i
  · change (residualCode _ 0).eval x = _
    rw [he 0]
    cases d <;> simp only [forceFunction,analyticForce,analyticField,MachineTorus.force,MachineCylinder.force,
      BurstTotal.force,RoutingArray.force,JointCalculus.lift,JointCalculus.projection_apply,horizontal,point,
      Matrix.cons_val_zero,Matrix.cons_val_one] <;> rfl
  · change (residualCode _ 1).eval x = _
    rw [he 1]
    cases d <;> simp only [forceFunction,analyticForce,analyticField,MachineTorus.force,MachineCylinder.force,
      BurstTotal.force,RoutingArray.force,JointCalculus.lift,JointCalculus.projection_apply,horizontal,point,
      Matrix.cons_val_zero,Matrix.cons_val_one] <;> rfl
  · exact eval_source d R L M w hx

theorem force_germ (d : Domain) (R L : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) {x : Fin 5 → ℝ} (hx : Good d R L x) (i) :
    (fun y => (force d SmoothBump.bound R L M w i).eval y) =ᶠ[𝓝 x]
      forceFunction (fun ν => analyticForce d ν M w) i :=
  (show ∀ᶠ y in 𝓝 x, Good d R L y from (good_open d R L).mem_nhds hx).mono (fun _ hy => eval_force d R L M w hy i)

end VelocityDetection.Effective.MachineRecipe
end

noncomputable section
namespace VelocityDetection.Effective.MachineRecipe
open Set Filter Function Turing
open scoped Topology ContDiff BigOperators
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem cutoffs_good (d : Domain) {q : Fin 5 → ℕ → ℚ} {x : Fin 5 → ℝ}
    (hq : Names q x) (hν : 0 < x 0) : Good d (spaceCutoff q) (timeCutoff q) x := by
  have h (i) : |x i-(q i 0:ℝ)| ≤ 1 := by simpa [accuracy] using hq i 0
  have ht : (q 1 0:ℝ)+2 ≤ timeCutoff q := by
    exact_mod_cast (Nat.le_ceil (q 1 0+2))
  have hR : |(q 2 0:ℝ)|+|(q 3 0:ℝ)|+3 ≤ spaceCutoff q := by
    exact_mod_cast (Nat.le_ceil (|q 2 0|+|q 3 0|+3))
  refine ⟨hν,by linarith [(abs_le.mp (h 1)).2],fun _ => ?_⟩
  have hi (i) : |x i| ≤ |(q i 0:ℝ)|+1 := by
    have hh := abs_add_le (x i-(q i 0:ℝ)) (q i 0:ℝ)
    simp only [sub_add_cancel] at hh
    linarith [h i]
  have hn : ‖(![x 2,x 3] : Coord 2)‖ ≤ |(q 2 0:ℝ)|+|(q 3 0:ℝ)|+1 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i <;> simp only [Real.norm_eq_abs] <;> change |x _| ≤ _
    · linarith [hi 2,abs_nonneg (q 3 0:ℝ)]
    · linarith [hi 3,abs_nonneg (q 2 0:ℝ)]
  linarith

theorem runTrial_correct (d : Domain) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (i : Fin 3) (is : List (Fin 5))
    {q : Fin 5 → ℕ → ℚ} {x : Fin 5 → ℝ} (hq : Names q x) (hν : 0 < x 0)
    (ε : ℚ) (k : ℕ) {r : ℚ} (hr : runTrial d SmoothBump.bound M w i is q ε k = some r) :
    |mixedD is (forceFunction (fun ν => analyticForce d ν M w) i) x-(r:ℝ)| ≤ (ε:ℝ) := by
  have hg := cutoffs_good d hq hν
  rw [← mixedD_congr (force_germ d _ _ M w hg i) is]
  exact trial_correct _ is hq (valid_force d _ _ M w hν i) ε k hr

theorem runTrial_terminates (d : Domain) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (i : Fin 3) (is : List (Fin 5))
    {q : Fin 5 → ℕ → ℚ} {x : Fin 5 → ℝ} (hq : Names q x) (hν : 0 < x 0)
    {ε : ℚ} (hε : 0 < ε) : ∃ k r, runTrial d SmoothBump.bound M w i is q ε k = some r :=
  trial_terminates _ is hq (valid_force d _ _ M w hν i) hε

end VelocityDetection.Effective.MachineRecipe
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology BigOperators

theorem flatRound_radius_tendsto_precision (p : Poly) {q : ℕ → ℚ} {x : ℝ}
    {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    (hq : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => ((flatRound p (q n) (κ n)).radius:ℝ)) atTop (𝓝 0) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have he := hq.eventually_lt_const hx
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    rw [flatRound_nonpos p (by exact_mod_cast hn.le)]
    norm_num
  · apply squeeze_zero (fun n => by exact_mod_cast flatRound_radius_nonneg p (q n) (κ n))
      (g := fun n => (polyBound (nextPoly p):ℝ)*|(q n:ℝ)|)
      (fun n => by exact_mod_cast flatRound_small_bound p (q n) (κ n))
    simpa using hq.abs.const_mul (polyBound (nextPoly p):ℝ)
  · have hi := hq.inv₀ (ne_of_gt hx)
    have hi_abs : Tendsto (fun n => |((q n)⁻¹:ℚ)|.cast) atTop (𝓝 |x⁻¹|) := by
      simpa only [Rat.cast_inv,Rat.cast_abs] using hi.abs
    have hb := hi_abs.eventually_lt_const (show |x⁻¹| < |x⁻¹|+1 by linarith)
    have hp := hq.eventually_const_lt hx
    let C : ℝ := |x⁻¹|+1
    have hC : 0 ≤ C := by dsimp [C] <;> positivity
    have hf : Tendsto (fun n : ℕ => C^(κ n)/((κ n).factorial:ℝ)) atTop (𝓝 0) :=
      (FloorSemiring.tendsto_pow_div_factorial_atTop C).comp hκ
    have he : Tendsto (fun n => (expError (-(q n)⁻¹) (κ n):ℝ)) atTop (𝓝 0) := by
      apply squeeze_zero' (g := fun n : ℕ => C^(κ n)/((κ n).factorial:ℝ)*2)
        (Filter.Eventually.of_forall (fun n => by exact_mod_cast expError_nonneg (-(q n)⁻¹) (κ n)))
        (by
          filter_upwards [hb] with n hn
          simp only [expError,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_abs,
            Rat.cast_inv,Rat.cast_natCast,Rat.cast_ofNat,abs_neg]
          gcongr
          simpa only [Rat.cast_abs,Rat.cast_inv] using hn.le)
        (by simpa using hf.mul_const 2)
    have hv : Tendsto (fun n => (polyEval p (q n)⁻¹:ℝ)) atTop (𝓝 ((poly p).eval x⁻¹)) := by
      simpa only [cast_polyEval,Rat.cast_inv,Function.comp_def] using ((poly p).continuous.tendsto x⁻¹).comp hi
    have he' : Tendsto (fun n => (|polyEval p (q n)⁻¹| *expError (-(q n)⁻¹) (κ n):ℝ)) atTop (𝓝 0) := by
      simpa only [Rat.cast_mul,Rat.cast_abs,mul_zero] using hv.abs.mul he
    have hden : Tendsto (fun n : ℕ => (κ n+1:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hκ)
    have hr : Tendsto (fun n : ℕ => C/(κ n+1:ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hden).const_mul C
    have hs := hr.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
    apply squeeze_zero' (g := fun n => (|polyEval p (q n)⁻¹| *expError (-(q n)⁻¹) (κ n):ℝ))
      (Filter.Eventually.of_forall (fun n => by exact_mod_cast flatRound_radius_nonneg p (q n) (κ n)))
      (by
        filter_upwards [hp,hb,hs] with n hpn hbn hsn
        have hrn : |(q n)⁻¹|/(κ n+1) ≤ (1/2:ℚ) := by
          have hd : (0:ℝ) < (κ n:ℝ)+1 := by positivity
          have hh : ((|(q n)⁻¹|/(κ n+1):ℚ):ℝ) < ((1/2:ℚ):ℝ) := by
            simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat]
              using (div_le_div_of_nonneg_right hbn.le hd.le).trans_lt hsn
          exact Rat.cast_le.mp hh.le
        exact_mod_cast flatRound_exp_bound p (by exact_mod_cast hpn) (κ n) hrn)
      he'

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.Ball
open Set Filter Function
open scoped Topology BigOperators

theorem converges_flat_precision (p : Poly) {a : ℕ → Ball} {x : ℝ} (ha : Converges a x)
    {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) :
    Converges (fun k => (a k).flat p (κ k)) (Effective.flat p x) := by
  have hr := flatRound_radius_tendsto_precision p hκ ha.1
  have hf : Tendsto (fun k => Effective.flat p ((a k).center:ℝ)) atTop (𝓝 (Effective.flat p x)) :=
    (contDiff_flat p).continuous.continuousAt.tendsto.comp ha.1
  have hc : Tendsto (fun k => ((flatRound p (a k).center (κ k)).center:ℝ)) atTop (𝓝 (Effective.flat p x)) := by
    apply tendsto_of_tendsto_of_dist hf
    apply squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hr
    simpa only [Real.dist_eq] using (flatRound_certifies p (a k).center (κ k)).2
  refine ⟨hc,?_⟩
  simpa only [flat,Rat.cast_add,Rat.cast_mul,mul_zero,zero_add] using
    (hr.add (ha.2.const_mul (polyBound (nextPoly p):ℝ)))

end VelocityDetection.Effective.Ball
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Set Filter Function
open scoped Topology BigOperators
variable {n : ℕ}

theorem round_converges_precision (e : Expr n) {a : ℕ → Fin n → Ball} {x : Fin n → ℝ}
    (ha : ∀ i, Ball.Converges (fun k => a k i) (x i)) (hv : e.Valid x)
    {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) :
    Ball.Converges (fun k => e.round (a k) (κ k)) (e.eval x) ∧
      ∀ᶠ k in atTop, e.safe (a k) (κ k) = true := by
  induction e with
  | rat q => exact ⟨Ball.converges_atom q,Eventually.of_forall (fun _ => rfl)⟩
  | var i => exact ⟨ha i,Eventually.of_forall (fun _ => rfl)⟩
  | add e f he hf | mul e f he hf =>
    obtain ⟨hec,hes⟩ := he hv.1
    obtain ⟨hfc,hfs⟩ := hf hv.2
    constructor
    · first | exact Ball.converges_add hec hfc | exact Ball.converges_mul hec hfc
    · filter_upwards [hes,hfs] with k hk hk'
      exact Bool.and_eq_true_iff.mpr ⟨hk,hk'⟩
  | neg e he =>
    obtain ⟨hc,hs⟩ := he hv
    exact ⟨Ball.converges_neg hc,hs⟩
  | flat p e he =>
    obtain ⟨hc,hs⟩ := he hv
    exact ⟨Ball.converges_flat_precision p hc hκ,hs⟩
  | inv e he =>
    obtain ⟨hc,hs⟩ := he hv.1
    refine ⟨Ball.converges_inv hc hv.2,?_⟩
    filter_upwards [hs,Ball.eventually_invSafe hc hv.2] with k hk hk'
    exact Bool.and_eq_true_iff.mpr ⟨hk,hk'⟩

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective.RationalBox
open Set Filter Function
open scoped Topology BigOperators
variable {n : ℕ} (Q : RationalBox n)

theorem compact_carrier : IsCompact Q.carrier := isCompact_Icc

theorem cell_nonneg (k : ℕ) (j : Fin n → Fin (k+2)) (i) : 0 ≤ (Q.cell k j i).radius :=
  div_nonneg (sub_nonneg.mpr (Q.ordered i)) (by positivity)

theorem center_mem (k : ℕ) (j : Fin n → Fin (k+2)) :
    (fun i => ((Q.cell k j i).center:ℝ)) ∈ Q.carrier := by
  have hj (i) : (0:ℝ) ≤ (j i:ℕ) ∧ (j i:ℕ) ≤ (k:ℝ)+1 :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast (show (j i:ℕ) ≤ k+1 by omega)⟩
  have ho (i) : (Q.lower i:ℝ) ≤ (Q.upper i:ℝ) := by exact_mod_cast Q.ordered i
  constructor <;> intro i <;> simp only [cell,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,
    Rat.cast_natCast,Rat.cast_one] <;> have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr (ho i)) (hj i).1) hk.le)
  · have hh := mul_le_mul_of_nonneg_left (hj i).2 (sub_nonneg.mpr (ho i))
    have hh' := (div_le_iff₀ hk).mpr hh
    linarith

theorem covers (k : ℕ) {x : Fin n → ℝ} (hx : x ∈ Q.carrier) :
    ∃ j : Fin n → Fin (k+2), ∀ i, (Q.cell k j i).Certifies (x i) := by
  have hlocal (i : Fin n) : ∃ j : Fin (k+2),
      |x i-((Q.lower i+(Q.upper i-Q.lower i)*(j:ℕ)/(k+1):ℚ):ℝ)| ≤
        ((Q.upper i-Q.lower i)/(k+1):ℚ) := by
    have hlo := hx.1 i
    have hhi := hx.2 i
    have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
    by_cases he : Q.lower i = Q.upper i
    · refine ⟨0,?_⟩
      have hx' : x i = (Q.lower i:ℝ) := le_antisymm (by simpa [he] using hhi) hlo
      simp [he,hx']
    have hd : (0:ℝ) < (Q.upper i:ℝ)-(Q.lower i:ℝ) := by
      exact_mod_cast sub_pos.mpr (lt_of_le_of_ne (Q.ordered i) he)
    let a : ℝ := (x i-(Q.lower i:ℝ))*((k:ℝ)+1)/((Q.upper i:ℝ)-(Q.lower i:ℝ))
    have ha0 : 0 ≤ a := div_nonneg (mul_nonneg (sub_nonneg.mpr hlo) hk.le) hd.le
    have ha : a ≤ (k:ℝ)+1 := by
      dsimp only [a]
      rw [div_le_iff₀ hd]
      nlinarith
    have hj : ⌊a⌋₊ < k+2 := by
      rw [Nat.floor_lt ha0]
      push_cast
      linarith
    refine ⟨⟨⌊a⌋₊,hj⟩,?_⟩
    have hfloor := Nat.floor_le ha0
    have hceil := Nat.lt_floor_add_one a
    have heq : a*((Q.upper i:ℝ)-(Q.lower i:ℝ)) =
        (x i-(Q.lower i:ℝ))*((k:ℝ)+1) := by dsimp [a]; field_simp
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one]
    apply abs_le.mpr
    constructor
    · have hcenter : ((Q.upper i:ℝ)-(Q.lower i:ℝ))*(⌊a⌋₊:ℝ)/((k:ℝ)+1) ≤ x i-(Q.lower i:ℝ) := by
        apply (div_le_iff₀ hk).mpr
        nlinarith [mul_le_mul_of_nonneg_right hfloor hd.le]
      have hr : 0 ≤ ((Q.upper i:ℝ)-(Q.lower i:ℝ))/((k:ℝ)+1) := div_nonneg hd.le hk.le
      linarith
    · apply (le_div_iff₀ hk).mpr
      nlinarith [mul_lt_mul_of_pos_right hceil hd,
        (div_mul_cancel₀ (((Q.upper i:ℝ)-(Q.lower i:ℝ))*(⌊a⌋₊:ℝ)) hk.ne')]
  choose j hj using hlocal
  exact ⟨j,fun i => ⟨Q.cell_nonneg k j i,hj i⟩⟩

theorem radius_tendsto {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    (j : ∀ k, Fin n → Fin (κ k+2)) (i) :
    Tendsto (fun k => ((Q.cell (κ k) (j k) i).radius:ℝ)) atTop (𝓝 0) := by
  have hden : Tendsto (fun k => (κ k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hκ)
  simpa only [cell,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,
    Rat.cast_mul,Rat.cast_inv,div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hden).const_mul ((Q.upper i:ℝ)-(Q.lower i:ℝ))

end VelocityDetection.Effective.RationalBox
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_EffectivePrescriptions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Effective.RationalBox
open Set Filter Function
open scoped Topology BigOperators
variable {n : ℕ} (Q : RationalBox n)

theorem eventually_safe (e : Expr n) (he : ∀ x ∈ Q.carrier, e.Valid x) :
    ∀ᶠ k in atTop, ∀ j : Fin n → Fin (k+2), e.safe (Q.cell k j) k = true := by
  classical
  by_contra h
  have hh := frequently_atTop.mp (not_eventually.mp h)
  have hbad : ∀ k, ∃ m, k ≤ m ∧ ∃ j : Fin n → Fin (m+2), e.safe (Q.cell m j) m ≠ true := by
    intro k
    obtain ⟨m,hm,hh⟩ := hh k
    exact ⟨m,hm,not_forall.mp hh⟩
  choose κ hκle j hj using hbad
  have hκ : Tendsto κ atTop atTop := tendsto_atTop_mono hκle tendsto_id
  obtain ⟨x,hx,σ,hσ,hlim⟩ := Q.compact_carrier.tendsto_subseq (fun k => Q.center_mem (κ k) (j k))
  have hprec := hκ.comp hσ.tendsto_atTop
  have hc (i) : Ball.Converges (fun k => Q.cell (κ (σ k)) (j (σ k)) i) (x i) := by
    refine ⟨?_,Q.radius_tendsto hprec (fun k => j (σ k)) i⟩
    exact (continuous_apply i).continuousAt.tendsto.comp hlim
  have hs := (e.round_converges_precision hc (he x hx) hprec).2
  obtain ⟨k,hk⟩ := hs.exists
  exact hj (σ k) hk

theorem boundTrial_correct (e : Expr n) (is : List (Fin n)) (k : ℕ) {C : ℚ}
    (h : Q.boundTrial e is k = some C) : 0 ≤ C ∧
      ∀ x ∈ Q.carrier, e.Valid x → |mixedD is (fun y => e.eval y) x| ≤ (C:ℝ) := by
  unfold boundTrial at h
  split_ifs at h with hs
  · cases Option.some.inj h
    refine ⟨Finset.sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)),?_⟩
    intro x hx he
    obtain ⟨j,hj⟩ := Q.covers k hx
    rw [e.mixedD_eval he is]
    have hbound := ((e.jet is).round_certifies hj k (hs j)).2
    have htri := abs_add_le ((e.jet is).eval x-(((e.jet is).round (Q.cell k j) k).center:ℝ))
      (((e.jet is).round (Q.cell k j) k).center:ℝ)
    simp only [sub_add_cancel] at htri
    have hsum := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin n → Fin (k+2) =>
        |((e.jet is).round (Q.cell k j) k).center| + |((e.jet is).round (Q.cell k j) k).radius|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
    have hsum' := Rat.cast_le (K := ℝ).mpr hsum
    simp only [Rat.cast_add,Rat.cast_abs] at hsum'
    linarith [le_abs_self (((e.jet is).round (Q.cell k j) k).radius:ℝ)]

theorem boundTrial_terminates (e : Expr n) (is : List (Fin n))
    (he : ∀ x ∈ Q.carrier, e.Valid x) : ∃ k C, Q.boundTrial e is k = some C := by
  obtain ⟨k,hk⟩ := (Q.eventually_safe (e.jet is) (fun x hx => e.valid_jet (he x hx) is)).exists
  refine ⟨k,∑ j : Fin n → Fin (k+2),
    (|((e.jet is).round (Q.cell k j) k).center| + |((e.jet is).round (Q.cell k j) k).radius|),?_⟩
  simp only [boundTrial,ite_eq_left hk]

end VelocityDetection.Effective.RationalBox
end

noncomputable section
namespace VelocityDetection.Effective.MachineRecipe
open Set Function Turing
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem box_good (d : Domain) (Q : RationalBox 5) (hQ : 0 < Q.lower 0)
    {x : Fin 5 → ℝ} (hx : x ∈ Q.carrier) :
    Good d (boxSpaceCutoff Q) (boxTimeCutoff Q) x := by
  have hν0 : (0:ℝ) < (Q.lower 0:ℝ) := by exact_mod_cast hQ
  have hν : 0 < x 0 := lt_of_lt_of_le hν0 (hx.1 0)
  have ht : (Q.upper 1:ℝ)+1 ≤ boxTimeCutoff Q := by
    exact_mod_cast (Nat.le_ceil (Q.upper 1+1))
  have hR : |(Q.lower 2:ℝ)|+|(Q.upper 2:ℝ)|+|(Q.lower 3:ℝ)|+|(Q.upper 3:ℝ)|+2 ≤
      boxSpaceCutoff Q := by
    exact_mod_cast (Nat.le_ceil (|Q.lower 2|+|Q.upper 2|+|Q.lower 3|+|Q.upper 3|+2))
  refine ⟨hν,by linarith [hx.2 1],fun _ => ?_⟩
  have hi (i) : |x i| ≤ |(Q.lower i:ℝ)|+|(Q.upper i:ℝ)| := by
    apply abs_le.mpr
    constructor <;> linarith [hx.1 i,hx.2 i,neg_abs_le (Q.lower i:ℝ),le_abs_self (Q.upper i:ℝ),
      abs_nonneg (Q.lower i:ℝ),abs_nonneg (Q.upper i:ℝ)]
  have hn : ‖(![x 2,x 3] : Coord 2)‖ ≤
      |(Q.lower 2:ℝ)|+|(Q.upper 2:ℝ)|+|(Q.lower 3:ℝ)|+|(Q.upper 3:ℝ)| := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i <;> simp only [Real.norm_eq_abs] <;> change |x _| ≤ _
    · linarith [hi 2,abs_nonneg (Q.lower 3:ℝ),abs_nonneg (Q.upper 3:ℝ)]
    · linarith [hi 3,abs_nonneg (Q.lower 2:ℝ),abs_nonneg (Q.upper 2:ℝ)]
  linarith

theorem runBoundTrial_correct (d : Domain) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (i : Fin 3) (is : List (Fin 5)) (Q : RationalBox 5) (hQ : 0 < Q.lower 0)
    (k : ℕ) {C : ℚ} (h : runBoundTrial d SmoothBump.bound M w i is Q k = some C) :
    0 ≤ C ∧ ∀ x ∈ Q.carrier,
      |mixedD is (forceFunction (fun ν => analyticForce d ν M w) i) x| ≤ (C:ℝ) := by
  obtain ⟨hC,hbound⟩ := Q.boundTrial_correct _ is k h
  refine ⟨hC,fun x hx => ?_⟩
  have hg := box_good d Q hQ hx
  rw [← mixedD_congr (force_germ d _ _ M w hg i) is]
  exact hbound x hx (valid_force d _ _ M w hg.1 i)

theorem runBoundTrial_terminates (d : Domain) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (i : Fin 3) (is : List (Fin 5)) (Q : RationalBox 5) (hQ : 0 < Q.lower 0) :
    ∃ k C, runBoundTrial d SmoothBump.bound M w i is Q k = some C :=
  Q.boundTrial_terminates _ is (fun _ hx => valid_force d _ _ M w (box_good d Q hQ hx).1 i)

end VelocityDetection.Effective.MachineRecipe
end

noncomputable section
namespace VelocityDetection.Effective.MachineRecipe.Program
open Turing
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem compile_represents (d : Domain) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) :
    (compile SmoothBump.bound M w).Represents d (fun ν => analyticForce d ν M w) := by
  constructor
  · intro i is q x hq hν ε hε
    constructor
    · apply Nat.rfindOpt_dom.mpr
      obtain ⟨k,r,hr⟩ := runTrial_terminates d M w i is hq hν hε
      exact ⟨k,r,hr⟩
    · intro r hr
      obtain ⟨k,hk⟩ := Nat.rfindOpt_spec hr
      exact runTrial_correct d M w i is hq hν ε k hk
  · intro i is Q hQ
    constructor
    · apply Nat.rfindOpt_dom.mpr
      obtain ⟨k,C,hC⟩ := runBoundTrial_terminates d M w i is Q hQ
      exact ⟨k,C,hC⟩
    · intro C hC
      obtain ⟨k,hk⟩ := Nat.rfindOpt_spec hC
      exact runBoundTrial_correct d M w i is Q hQ k hk

end VelocityDetection.Effective.MachineRecipe.Program
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MainResult
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection
open Set Function MeasureTheory Turing
open scoped ContDiff
open Effective Effective.MachineRecipe

theorem main_result_oai :
    ∃ B : ℕ, 0 < B ∧
      (∀ s : ℝ, |deriv (deriv SmoothBump.profile) s| ≤ (B:ℝ)) ∧
    ∀ (ν : ℝ), 0 < ν → ComputableReal ν →
    ∀ (b N : ℕ) [NeZero b] [NeZero N]
      (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)),
    ∃ (Ftor Fcyl : ℝ → VectorField 3),
      (compile B M w).Represents .torus Ftor ∧
      (compile B M w).Represents .cylinder Fcyl ∧
      (ContDiff ℝ ∞ (uncurry (Ftor ν)) ∧
        (∀ t, FactorsThrough (Ftor ν t) PeriodicSpace.cover) ∧
        (∃ K : Set (Coord 2), IsCompact K ∧ (∀ X ∈ K, ∀ i, X i ∈ Ioo (0:ℝ) 1) ∧
          ∀ t X, PeriodicSpace.cover (horizontal X) ∉ PeriodicSpace.cover '' K → Ftor ν t X = 0) ∧
        (∀ T d, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ X,
          ‖iteratedFDeriv ℝ d (uncurry (Ftor ν)) (t,X)‖ ≤ C) ∧
        ∃ u : VectorField 3,
          ContDiff ℝ ∞ (uncurry u) ∧ TorusClass.ComparisonClass u (fun _ _ => 0) ∧
          NavierStokes ν u (fun _ _ => 0) (Ftor ν) ∧
          (Observation.torusEvent u ↔ (TM0.eval M w).Dom) ∧
          ∀ (v : VectorField 3) (p : ScalarField 3), TorusClass.ComparisonClass v p →
            NavierStokes ν v p (Ftor ν) →
            ∀ t ≥ 0, (∀ X, v t X = u t X) ∧ (∀ X, p t X = 0)) ∧
      (ContDiff ℝ ∞ (uncurry (Fcyl ν)) ∧
        UniformDerivatives.Bounded (fun _ : Unit => uncurry (Fcyl ν)) ∧
        (∀ t X z, Fcyl ν t (update X 2 z) = Fcyl ν t X) ∧
        (∀ T : ℝ, ∃ K : Set (Coord 2), IsCompact K ∧ ∀ t ∈ Icc (0:ℝ) T,
          ∀ X : Coord 3, horizontal X ∉ K → Fcyl ν t X = 0) ∧
        ∃ u : VectorField 3,
          ContDiff ℝ ∞ (uncurry u) ∧
          Cylinder.ComparisonClass (fun t x => u t (Cylinder.join x)) (fun _ _ => 0) ∧
          NavierStokes ν u (fun _ _ => 0) (Fcyl ν) ∧
          (∀ t ≥ 0, (∀ x, 0 ≤ u t (Cylinder.join x) 2) ∧
            Integrable (fun x => u t (Cylinder.join x) 2) Cylinder.measure) ∧
          (Observation.planeEvent u ↔ (TM0.eval M w).Dom) ∧
          ∀ (v : VectorField 3) (p : ScalarField 3),
            Cylinder.ComparisonClass (fun t x => v t (Cylinder.join x))
              (fun t x => p t (Cylinder.join x)) →
            NavierStokes ν v p (Fcyl ν) →
            ∀ t ≥ 0, (∀ X, v t X = u t X) ∧ (∀ X, p t X = 0)) := by
  refine ⟨SmoothBump.bound,SmoothBump.bound_pos,SmoothBump.second_bound,?_⟩
  intro ν hν _hcomputable b N _ _ M w
  exact ⟨(fun μ => MachineTorus.force μ M w), (fun μ => MachineCylinder.force μ M w),
    Program.compile_represents .torus M w, Program.compile_represents .cylinder M w,
    MachineTorus.analytic_result ν hν M w, MachineCylinder.analytic_result ν hν M w⟩

end VelocityDetection
end

end OAI
end

theorem solution : type_of% @OAI.VelocityDetection.main_result_oai := @OAI.VelocityDetection.main_result_oai
