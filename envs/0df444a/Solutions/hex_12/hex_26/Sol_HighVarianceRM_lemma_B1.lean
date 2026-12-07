-- Prove2me | solution 1 for HighVarianceRM.lemma_B1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T05:50:00.804603+00:00
-- url     : https://prove2.me/submissions/45987bb8-b650-4a3f-8947-446b9bd0fd2b

import Mathlib
import Definitions.hex_d8.hex_a0.Def_HighVarianceRM_Instance
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace HighVarianceRM

theorem bernoulli_mgf_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (N : Ω→ℕ) (hm : Measurable N)
    (h01 : ∀ ω, N ω=0 ∨ N ω=1) (t : ℝ) :
    mgf (fun ω => (N ω:ℝ)) P t = 1+(Real.exp t-1)*P.real {ω | N ω=1} := by
  let S : Set Ω := {ω | N ω=1}
  have hS : MeasurableSet S := (measurableSet_singleton (1:ℕ)).preimage hm
  let f := S.indicator (fun _ => Real.exp t-1)
  have E : (fun ω => Real.exp (t*(N ω:ℝ))) = fun ω => 1+f ω := by
    funext ω
    rcases h01 ω with h | h <;> simp [h,f,S]
  have hi : Integrable f P := (integrable_const (Real.exp t-1)).integrableOn.integrable_indicator hS
  unfold mgf
  rw [E,integral_add (integrable_const _) hi]
  dsimp only [f]
  rw [integral_indicator_const _ hS]
  simp [S,smul_eq_mul,mul_comm]

theorem bernoulli_sum_chernoff {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (N : Fin T→Ω→ℕ) (hm : ∀ i, Measurable (N i))
    (hind : iIndepFun N P) (h01 : ∀ i ω,N i ω=0 ∨ N i ω=1)
    (cap : ℕ) (t : ℝ) (ht : 0≤t) :
    P.real {ω | cap ≤ ∑ i,N i ω} ≤
      Real.exp (-t*(cap:ℝ)+(Real.exp t-1)*∑ i,P.real {ω | N i ω=1}) := by
  let X (i : Fin T) (ω : Ω) : ℝ := N i ω
  let p (i : Fin T) : ℝ := P.real {ω | N i ω=1}
  have hX (i) : Measurable (X i) := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hm i)
  have hi : iIndepFun X P := hind.comp (fun (_ : Fin T) (n : ℕ) => (n:ℝ)) (fun _ => measurable_of_countable _)
  have hI (i : Fin T) : Integrable (fun ω => Real.exp (t*X i ω)) P := by
    refine Integrable.of_mem_Icc 1 (Real.exp t) ((measurable_const.mul (hX i)).exp.aemeasurable) ?_
    apply Filter.Eventually.of_forall
    intro ω
    have hh : 1≤Real.exp t := by simpa using Real.exp_le_exp.mpr ht
    rcases h01 i ω with h | h <;> simp [X,h,hh]
  have hsum : Integrable (fun ω => Real.exp (t*(∑ i,X i) ω)) P :=
    hi.integrable_exp_mul_sum hX (fun i (_ : i∈Finset.univ) => hI i)
  have Hset : {ω | cap≤∑ i,N i ω} = {ω | (cap:ℝ)≤(∑ i,X i) ω} := by
    ext ω
    simp only [Set.mem_setOf_eq,Finset.sum_apply,X,← Nat.cast_sum,Nat.cast_le]
  have HM : mgf (∑ i,X i) P t ≤ Real.exp ((Real.exp t-1)*∑ i,p i) := by
    rw [hi.mgf_sum hX,Finset.mul_sum,Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => ?_)
    change mgf (fun ω => (N i ω:ℝ)) P t≤Real.exp ((Real.exp t-1)*p i)
    rw [bernoulli_mgf_exact (N i) (hm i) (h01 i)]
    linarith only [Real.add_one_le_exp ((Real.exp t-1)*p i)]
  rw [Hset]
  calc
    _ ≤ Real.exp (-t*(cap:ℝ))*mgf (∑ i,X i) P t := measure_ge_le_exp_mul_mgf _ ht hsum
    _ ≤ Real.exp (-t*(cap:ℝ))*Real.exp ((Real.exp t-1)*∑ i,p i) :=
      mul_le_mul_of_nonneg_left HM (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

theorem log_rational_bernstein (θ : ℝ) (h0 : 0<θ) (h1 : θ≤1) :
    (3/2)*(1-θ)^2/(2*θ+1) ≤ -Real.log θ-1+θ := by
  let f (x : ℝ) := -Real.log x-1+x-(3/2)*(1-x)^2/(2*x+1)
  have H (x : ℝ) (hx : x∈Set.Icc θ 1) :
      HasDerivAt f (-((1-x)^3/(x*(2*x+1)^2))) x := by
    have hxp := h0.trans_le hx.1
    have hn : 2*x+1≠0 := by positivity
    have hxid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have ha := ((Real.hasDerivAt_log hxp.ne').neg.sub_const 1).add hxid
    have hb := (((hasDerivAt_const x (1:ℝ)).sub hxid).pow 2).const_mul (3/2)
    have hc := (hxid.const_mul 2).add_const 1
    have hd := ha.sub (hb.div hc hn)
    convert hd using 1 <;> first | rfl | (simp only [Pi.sub_apply, Pi.pow_apply]; field_simp [hxp.ne',hn] <;> ring)
  have hp : AntitoneOn f (Set.Icc θ 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc θ 1)
      (fun x hx => (H x hx).continuousAt.continuousWithinAt)
      (fun x hx => (H x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hmem := interior_subset hx
        rw [(H x hmem).deriv]
        exact neg_nonpos.mpr (div_nonneg (pow_nonneg (sub_nonneg.mpr hmem.2) _) (by
          exact mul_nonneg (h0.le.trans hmem.1) (sq_nonneg _))))
  have E := hp ⟨le_rfl,h1⟩ ⟨h1,le_rfl⟩ h1
  have F : f 1=0 := by dsimp [f]; norm_num
  rw [F] at E
  exact sub_nonneg.mp E

theorem b1_full {R J : Type*} [Fintype R] [Nonempty R] [Fintype J] {T : ℕ} (I : Instance R J T)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {y : Fin T → J → ℝ} (hy : I.Feasible y) (i : R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : Fin T → Ω → ℕ) (hNm : ∀ t, Measurable (N t)) (hind : iIndepFun N P)
    (hN01 : ∀ t ω, N t ω = 0 ∨ N t ω = 1)
    (hNp : ∀ t, P.real {ω | N t ω = 1} = θ * ∑ j, if i ∈ I.A j then y t j else 0) :
    P.real {ω | I.c i ≤ ∑ t, N t ω} ≤
      Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) := by
  have hmin : I.cmin≤(I.c i:ℝ) := by
    unfold Instance.cmin
    exact_mod_cast Finset.inf'_le I.c (Finset.mem_univ i)
  have hsum : (∑ t,P.real {ω | N t ω=1})≤θ*(I.c i:ℝ) := by
    simp_rw [hNp]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hy.capacity i) hθ0
  by_cases h : θ=0
  · have H := bernoulli_sum_chernoff N hNm hind hN01 (I.c i) (3/2) (by norm_num)
    refine H.trans (Real.exp_le_exp.mpr ?_)
    rw [h] at hsum ⊢
    have U := mul_nonpos_of_nonneg_of_nonpos (show 0≤Real.exp (3/2)-1 by
      exact sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr (by norm_num : (0:ℝ)≤3/2))) (by simpa using hsum)
    simp only [sub_zero,one_pow,mul_one,zero_mul,zero_add,div_one]
    linarith only [hmin,U]
  · have hθ : 0<θ := lt_of_le_of_ne hθ0 (Ne.symm h)
    let t := -Real.log θ
    have ht : 0≤t := neg_nonneg.mpr (Real.log_nonpos hθ.le hθ1)
    have hE : Real.exp t=1/θ := by dsimp [t]; rw [Real.exp_neg,Real.exp_log hθ,one_div]
    have Hp : 0≤Real.exp t-1 := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr ht)
    refine (bernoulli_sum_chernoff N hNm hind hN01 (I.c i) t ht).trans (Real.exp_le_exp.mpr ?_)
    have HB := log_rational_bernstein θ hθ hθ1
    let B : ℝ := (3/2)*(1-θ)^2/(2*θ+1)
    have hB : 0≤B := by dsimp [B]; positivity
    calc
      _ ≤ -t*(I.c i:ℝ)+(Real.exp t-1)*(θ*(I.c i:ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsum Hp) _
      _ = -(-Real.log θ-1+θ)*(I.c i:ℝ) := by rw [hE]; dsimp [t]; field_simp [hθ.ne']; ring
      _ ≤ -B*(I.c i:ℝ) := mul_le_mul_of_nonneg_right (neg_le_neg HB) (Nat.cast_nonneg _)
      _ ≤ -B*I.cmin := mul_le_mul_of_nonpos_left hmin (neg_nonpos.mpr hB)
      _ = _ := by dsimp [B]; ring

#print axioms b1_full
end HighVarianceRM
open MeasureTheory ProbabilityTheory HighVarianceRM
open scoped Classical

theorem solution {R J : Type*} [Fintype R] [Nonempty R] [Fintype J] {T : ℕ} (I : Instance R J T)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {y : Fin T → J → ℝ} (hy : I.Feasible y) (i : R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : Fin T → Ω → ℕ) (hNm : ∀ t, Measurable (N t)) (hind : iIndepFun N P)
    (hN01 : ∀ t ω, N t ω = 0 ∨ N t ω = 1)
    (hNp : ∀ t, P.real {ω | N t ω = 1} = θ * ∑ j, if i ∈ I.A j then y t j else 0) :
    P.real {ω | I.c i ≤ ∑ t, N t ω} ≤
      Real.exp (-((3 / 2) * (1 - θ) ^ 2 * I.cmin / (2 * θ + 1))) :=
  b1_full I hθ0 hθ1 hy i N hNm hind hN01 hNp

#print axioms solution
