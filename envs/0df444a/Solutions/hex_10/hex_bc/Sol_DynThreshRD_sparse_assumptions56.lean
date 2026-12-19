-- Prove2me | solution 1 for DynThreshRD.sparse_assumptions56
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:15:44.923165+00:00
-- url     : https://prove2.me/submissions/7e5682f7-be49-48c7-b5c4-942c9c6db0e5

import Theorems.hex_2d.hex_60.Thm_DynThreshRD_sparse_discounted_envelopes
import Theorems.hex_47.hex_c4.Thm_DynThreshRD_sparse_moment_bounds
import Theorems.hex_31.hex_df.Thm_DynThreshRD_sparse_density_curvature
import Theorems.hex_4b.hex_ff.Thm_DynThreshRD_sparse_outcome_moments
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
private lemma kernel : KernelOK triangle := by
  refine ⟨continuous_const.max (continuous_const.sub continuous_abs),fun _ => le_max_left _ _,fun u hu => max_eq_left (by linarith),0,by norm_num,by norm_num [triangle]⟩
private lemma qflat (t : ℕ) (s : PHist t) (R : Resp) (a : Bool) :
    (fun z : ℝ => Q model ⊤ (1/2) 0 R t s z a) = fun _ : ℝ => Q model ⊤ (1/2) 0 R t s 0 a :=
  funext fun z => ((sparse_moment_bounds.1 t s z a).1 R).1
private lemma twice (v : ℝ) : TwiceDiffOn 0 (1/4) (fun _ : ℝ => v) := by
  refine ⟨differentiableOn_const _,?_⟩
  rw [derivWithin_fun_const]; exact differentiableOn_const _
private lemma d2 (v z : ℝ) : d2within 0 (1/4) (fun _ : ℝ => v) z = 0 := by
  unfold d2within; rw [derivWithin_fun_const]; exact congrFun (derivWithin_fun_const _ _) z

theorem solution : Assumptions56 model ⊤ (1/2) 0 density triangle := by
  obtain ⟨C,hC,hs⟩ := sparse_density_curvature
  have hi : 1 ≤ initBound := by unfold initBound; linarith [integral_nonneg (f := fun j : ℕ => ((j:ℝ)+1)^2) (μ := geom) (fun _ => sq_nonneg _)]
  obtain ⟨hE,hS,hD⟩ := sparse_discounted_envelopes initBound (zero_le_one.trans hi)
  refine ⟨1/4,fun _ _ => 1,fun t s => initBound * envelope t s,?_,?_⟩
  · refine ⟨kernel,?_,by norm_num,?_,?_,?_⟩
    · intro t _
      refine .of_forall fun ω R a => ?_
      have eq : (fun z : ℝ => m2 model ⊤ (1/2) 0 R t (St ω t) z a) = fun _ : ℝ => m2 model ⊤ (1/2) 0 R t (St ω t) 0 a :=
        funext fun z => ((sparse_moment_bounds.1 t _ z a).1 R).2
      rw [eq]; exact continuousAt_const
    · intro t _
      refine ⟨measurable_const,measurable_const.mul (hE t).1,.of_forall fun ω => ⟨one_le_mul_of_one_le_of_one_le hi ((hE t).2.1 _),?_⟩⟩
      intro z hz
      have hh : z ∈ Icc ((0:ℝ)-1/4) (0+1/4) := by constructor <;> linarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
      exact ⟨max_le ((hs t _).2.1 z hh).2 le_rfl,fun a => (sparse_moment_bounds.1 t _ z a).2.2⟩
    · simp only [le_top,if_true,mul_one]
      have mm (t : ℕ) : Measurable (fun ω => ENNReal.ofReal ((1/2:ℝ)^t * (initBound * envelope t (St ω t)))) :=
        (measurable_const.mul (measurable_const.mul ((hE t).1.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)))).ennreal_ofReal
      rw [lintegral_tsum (fun t => (mm t).aemeasurable)]
      simp_rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact hS
    · exact ⟨sparse_outcome_moments.choose,fun t _ => sparse_outcome_moments.choose_spec t⟩
  · refine ⟨1/4,by norm_num,fun t s => C * envelope t s,fun _ _ => 1,?_,?_,?_,?_⟩
    · intro t _
      refine ⟨measurable_const.mul (hE t).1,measurable_const,fun s => ⟨(hs t s).1,fun R a => ?_,fun z hz => ⟨?_,fun a => ?_⟩⟩⟩
      · rw [qflat]; exact twice _
      · exact max_le ((hs t s).2.1 z hz).1 (one_le_mul_of_one_le_of_one_le hC ((hE t).2.1 s))
      · rw [qflat,qflat,d2,d2]; norm_num
    · simpa only [le_top,if_true,one_mul] using (sparse_discounted_envelopes C (zero_le_one.trans hC)).2.1
    · simpa only [le_top,true_and,mul_one] using hD
    · intro t _
      refine .of_forall fun ω a => ?_
      have eq : (fun z : ℝ => crossMoment model ⊤ (1/2) 0 t (St ω t) z a) = fun _ : ℝ => crossMoment model ⊤ (1/2) 0 t (St ω t) 0 a :=
        funext fun z => (sparse_moment_bounds.1 t _ z a).2.1
      rw [eq]; exact continuousAt_const
