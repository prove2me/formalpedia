-- Prove2me | solution 1 for RoulletRioul2026.lem_elas_decreasing
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T01:39:15.596067+00:00
-- url     : https://prove2.me/submissions/4941dbc6-d714-41b9-96db-fa727cf3c898

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

open Real Set Filter Topology RoulletRioul2026
noncomputable section
namespace Ternary

lemma sum3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := by
  have e : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [e]
  simp [show (1 : ZMod 3) ≠ 2 by decide, show (0 : ZMod 3) ≠ 2 by decide, add_assoc]

open Filter Topology
def p (x : ℝ) := (1+2*x)/3
def q (x : ℝ) := (1-x)/3
def f (x : ℝ) := (2/3)*(log (q x) - log (p x))

lemma dp (x : ℝ) : HasDerivAt p (2/3) x := by
  simpa [p] using! (((hasDerivAt_id' x).const_mul 2).const_add 1).div_const 3

lemma dq (x : ℝ) : HasDerivAt q (-1/3) x := by
  simpa [q] using! ((hasDerivAt_id' x).const_sub 1).div_const 3

lemma good : ∀ᶠ x in 𝓝 (0:ℝ), p x ≠ 0 ∧ q x ≠ 0 :=
  ((dp 0).continuousAt.eventually_ne (by norm_num [p])).and
    ((dq 0).continuousAt.eventually_ne (by norm_num [q]))

lemma ephi : deriv phi3 =ᶠ[𝓝 0] f := by
  have eq : phi3 = fun x => negMulLog (p x) + negMulLog (q x) + negMulLog (q x) := by
    funext x
    rw [phi3,ent,sum3]
    simp [symDist,p,q,show (2 : ZMod 3) ≠ 0 by decide]
  rw [eq]
  filter_upwards [good] with x hx
  have a := (hasDerivAt_negMulLog hx.1).comp x (dp x)
  have b := (hasDerivAt_negMulLog hx.2).comp x (dq x)
  exact ((a.add b).add b).deriv.trans (by unfold f; ring)

lemma af : AnalyticAt ℝ f 0 := by
  have hp : AnalyticAt ℝ p 0 := by unfold p; fun_prop
  have hq : AnalyticAt ℝ q 0 := by unfold q; fun_prop
  exact analyticAt_const.mul ((hq.log (by norm_num [q])).sub (hp.log (by norm_num [p])))

lemma df : deriv f =ᶠ[𝓝 0] fun x => 2/3 * ((-1/3) / q x - (2/3) / p x) := by
  filter_upwards [good] with x hx
  exact ((((dq x).log hx.2).sub ((dp x).log hx.1)).const_mul (2/3)).deriv

lemma first : deriv f 0 = -2 := by
  rw [df.eq_of_nhds]
  norm_num [p,q]

lemma second : deriv (deriv f) 0 = 2 := by
  rw [df.deriv_eq]
  have a := (hasDerivAt_const (0:ℝ) (-1/3:ℝ)).div (dq 0) (by norm_num [q])
  have b := (hasDerivAt_const (0:ℝ) (2/3:ℝ)).div (dp 0) (by norm_num [p])
  exact ((a.sub b).const_mul (2/3)).deriv.trans (by norm_num [p,q])

def g := dslope f 0

lemma ag : AnalyticAt ℝ g 0 := by
  obtain ⟨w,hw⟩ := af
  exact ⟨w.fslope,hw.has_fpower_series_dslope_fslope⟩

lemma g0 : g 0 = -2 := by rw [g,dslope_same,first]

lemma fac (x : ℝ) : x * g x = f x := by
  simpa [smul_eq_mul,g] using sub_smul_dslope_of_zero (f := f) (a := 0)
    (by norm_num [f,p,q]) x

lemma dg : deriv g 0 = 1 := by
  have e : deriv f =ᶠ[𝓝 0] fun x => g x + x * deriv g x := by
    filter_upwards [ag.eventually_analyticAt] with x hx
    have a := (hasDerivAt_id' x).mul hx.differentiableAt.hasDerivAt
    have b : (fun x : ℝ => x) * g = f := funext fac
    erw [b,one_mul] at a
    exact a.deriv
  have h := second
  rw [e.deriv_eq] at h
  have a := (ag.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id' (0:ℝ)).mul ag.deriv.differentiableAt.hasDerivAt)).deriv
  erw [a] at h
  linarith

def extE := deriv f / g
lemma aeE : AnalyticAt ℝ extE 0 := af.deriv.div ag (by rw [g0]; norm_num)

lemma de : deriv extE 0 = -1/2 := by
  have a := (af.deriv.differentiableAt.hasDerivAt.div ag.differentiableAt.hasDerivAt
    (by rw [g0]; norm_num)).deriv
  rw [extE,a,second,first,g0,dg]
  norm_num

lemma agree : elasticity phi3 =ᶠ[𝓝[>] 0] extE := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds ephi,
    eventually_nhdsWithin_of_eventually_nhds ephi.deriv] with x hx h1 h2
  change 0 < x at hx
  change deriv phi3 x = f x at h1
  change deriv (deriv phi3) x = deriv f x at h2
  rw [elasticity,h1,h2,← fac x,extE,Pi.div_apply,mul_neg,neg_div_neg_eq,
    mul_div_mul_left _ _ hx.ne']

end Ternary
open Ternary

theorem solution :
    Tendsto (deriv (elasticity phi3)) (𝓝[>] 0) (𝓝 (-1 / 2)) ∧
      ∃ s₀ ∈ Ioc (0 : ℝ) 1, StrictAntiOn (elasticity phi3) (Ioo 0 s₀) := by
  have h : Tendsto (deriv extE) (𝓝[>] 0) (𝓝 (-1/2)) := by
    rw [← de]
    exact aeE.deriv.continuousAt.continuousWithinAt
  obtain ⟨b,hb,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp agree
  have heq : EqOn (elasticity phi3) extE (Ioo 0 b) := fun _ hx => he hx
  have ht : Tendsto (deriv (elasticity phi3)) (𝓝[>] 0) (𝓝 (-1/2)) := by
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsGT hb] with x hx
    exact (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).deriv_eq.symm
  refine ⟨ht,?_⟩
  have hn : ∀ᶠ x in 𝓝[>] (0:ℝ), deriv (elasticity phi3) x < 0 := ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  refine ⟨min a 1, ⟨lt_min ha zero_lt_one,min_le_right _ _⟩,?_⟩
  have hh : ∀ x ∈ Ioo 0 (min a 1), deriv (elasticity phi3) x < 0 :=
    fun x hx => ha' ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun x hx => ?_) (fun x hx => hh x (interior_subset hx))
  exact (differentiableAt_of_deriv_ne_zero (hh x hx).ne).continuousAt.continuousWithinAt

end
